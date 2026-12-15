#!/usr/bin/env python3
"""A miniature Rego-flavoured policy evaluator.

Written for the spec-rego desk round entry: it writes and validates the
DESK.json entry file and evaluates an honest subset of Rego-style rules
(complete rules with defaults over `input`, equality / ordering
comparisons, `some x in xs` iteration, `not` negation, and the `count`
builtin) so the entry ships with runnable, tested policy code rather
than a placeholder. Undefined references make an expression false,
mirroring Rego's undefined semantics instead of raising.
"""
import json
import os
import re
import sys

DESK = {"schema": "makefun/desk-entry/v1", "campaign": "spec-rego"}

TOKEN_RE = re.compile(
    r"\s*(==|!=|>=|<=|>|<|:=|=|\{|\}|\(|\)|,|\"[^\"]*\"|[A-Za-z_][\w.]*|\d+(?:\.\d+)?)"
)
OPS = ("==", "!=", ">=", "<=", ">", "<")


def tokenize(text):
    tokens, pos = [], 0
    while pos < len(text):
        m = TOKEN_RE.match(text, pos)
        if not m:
            if text[pos].isspace():
                pos += 1
                continue
            raise ValueError(f"bad character {text[pos]!r} at {pos}")
        tokens.append(m.group(1))
        pos = m.end()
    return tokens


def resolve(ref, env, inp):
    """Resolve a dotted ref; missing keys are undefined (None)."""
    if ref in env:
        return env[ref]
    parts = ref.split(".")
    if parts[0] in env:  # bound variable with field access, e.g. item.port
        cur = env[parts[0]]
        for p in parts[1:]:
            if not isinstance(cur, dict) or p not in cur:
                return None
            cur = cur[p]
        return cur
    if parts[0] == "input":
        cur = inp
        for p in parts[1:]:
            if not isinstance(cur, dict) or p not in cur:
                return None
            cur = cur[p]
        return cur
    if ref == "true":
        return True
    if ref == "false":
        return False
    return None


def value_of(tok, env, inp):
    if tok.startswith('"'):
        return json.loads(tok)
    if re.fullmatch(r"\d+(\.\d+)?", tok):
        return float(tok) if "." in tok else int(tok)
    return resolve(tok, env, inp)


def operand(tokens, env, inp):
    """An operand is a literal/ref, or count(ref)."""
    if len(tokens) == 4 and tokens[0] == "count" and tokens[1] == "(":
        val = resolve(tokens[2], env, inp)
        return len(val) if isinstance(val, (list, dict, str)) else None
    if len(tokens) == 1:
        return value_of(tokens[0], env, inp)
    raise ValueError(f"bad operand: {tokens}")


def eval_expr(tokens, env, inp):
    """Evaluate `lhs OP rhs`, `x in xs`, or a bare truthy reference."""
    if tokens and tokens[0] == "not":
        return not eval_expr(tokens[1:], env, inp)
    if "in" in tokens:
        i = tokens.index("in")
        needle = operand(tokens[:i], env, inp)
        hay = operand(tokens[i + 1:], env, inp)
        return hay is not None and needle in hay
    for op in OPS:
        if op in tokens:
            i = tokens.index(op)
            left = operand(tokens[:i], env, inp)
            right = operand(tokens[i + 1:], env, inp)
            if left is None or right is None:
                return False  # undefined comparison is undefined, not true
            return {"==": left == right, "!=": left != right,
                    ">=": left >= right, "<=": left <= right,
                    ">": left > right, "<": left < right}[op]
    return bool(operand(tokens, env, inp))


def eval_body(body, inp):
    """A rule body is `;`-separated expressions, all must hold.

    `some x in input.items` binds x to each element in turn; the body
    holds when some binding makes every remaining expression true.
    Multiple `some` bindings nest.
    """
    exprs = [e.strip() for e in body.split(";") if e.strip()]
    somes = [e for e in exprs if e.startswith("some ")]
    rest = [e for e in exprs if not e.startswith("some ")]
    bindings = [{}]
    for s in somes:
        m = re.fullmatch(r"some\s+(\w+)\s+in\s+([\w.]+)", s)
        if not m:
            raise ValueError(f"bad some expression: {s}")
        var, ref = m.groups()
        nxt = []
        for env in bindings:
            items = resolve(ref, env, inp) or []
            nxt.extend({**env, var: item} for item in items)
        bindings = nxt
    return any(all(eval_expr(tokenize(e), env, inp) for e in rest)
               for env in bindings)


def evaluate(policy, inp):
    """policy: {rule: {"default": v, "bodies": [body, ...]}}

    A rule is true when any body holds (Rego's incremental definition
    for boolean complete rules); otherwise its default applies.
    """
    out = {}
    for name, rule in policy.items():
        if isinstance(rule, list):
            rule = {"default": False, "bodies": rule}
        out[name] = True if any(eval_body(b, inp) for b in rule["bodies"]) \
            else rule.get("default", False)
    return out


POLICY = {
    "allow": {"default": False, "bodies": [
        'input.user.role == "admin"',
        'some g in input.user.groups; g == "editors"',
        '"oncall" in input.user.groups; not input.maintenance',
    ]},
    "deny": {"default": False, "bodies": [
        "input.request.port > 1024; input.request.public == true",
        "count(input.user.groups) == 0; input.user.role != \"admin\"",
    ]},
    "audited": {"default": True, "bodies": [
        "some s in input.servers; s.tls == false",
    ]},
}

CASES = [
    ({"user": {"role": "admin", "groups": []},
      "request": {"port": 80, "public": True},
      "servers": [{"tls": True}]},
     {"allow": True, "deny": False, "audited": True}),
    ({"user": {"role": "guest", "groups": ["editors"]},
      "request": {"port": 8080, "public": True},
      "servers": [{"tls": True}, {"tls": False}]},
     {"allow": True, "deny": True, "audited": True}),
    ({"user": {"role": "guest", "groups": ["viewers"]},
      "request": {"port": 22, "public": False}, "servers": []},
     {"allow": False, "deny": False, "audited": True}),
    ({"user": {"role": "guest", "groups": ["oncall"]},
      "request": {"port": 443, "public": True}, "maintenance": True,
      "servers": [{"tls": True}]},
     {"allow": False, "deny": False, "audited": True}),
    ({"user": {"role": "guest", "groups": []},
      "request": {"port": 443, "public": True}, "servers": []},
     {"allow": False, "deny": True, "audited": True}),
]


def write_and_check_desk(entry_dir):
    path = os.path.join(entry_dir, "DESK.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(DESK, f)
        f.write("\n")
    with open(path, encoding="utf-8") as f:
        loaded = json.load(f)
    assert loaded == DESK and set(loaded) == {"schema", "campaign"}, loaded
    return path


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    desk_path = write_and_check_desk(os.path.join(here, "entry"))
    for inp, want in CASES:
        got = evaluate(POLICY, inp)
        assert got == want, (inp, got, want)
        print("ok", json.dumps(got))
    print(f"{len(CASES)} policy cases passed; DESK.json written to {desk_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
