"""Copy Python syntax into Lean, one construct at a time. An exported proof trusts this copy."""

import ast

COMPARE = {
    ast.Eq: "eq",
    ast.NotEq: "ne",
    ast.Lt: "lt",
    ast.LtE: "le",
    ast.Gt: "gt",
    ast.GtE: "ge",
}


def nest(name, parts):
    """Group from the right, as in a and (b and c)."""
    *others, text = parts
    for part in reversed(others):
        text = f"(.{name} {part} {text})"
    return text


def expression(node):
    match node:
        case ast.Name(id=name):
            return f'(.name "{name}")'
        case ast.Constant(value=bool(value)):
            return f"(.bool {str(value).lower()})"
        case ast.Constant(value=int(value)):
            return f"(.int {value})"
        case ast.UnaryOp(op=ast.USub(), operand=a):
            return f"(.neg {expression(a)})"
        case ast.UnaryOp(op=ast.Not(), operand=a):
            return f"(.not {expression(a)})"
        case ast.BinOp(left=a, op=ast.Add(), right=b):
            return f"(.add {expression(a)} {expression(b)})"
        case ast.BinOp(left=a, op=ast.Sub(), right=b):
            return f"(.sub {expression(a)} {expression(b)})"
        case ast.BoolOp(op=ast.And(), values=parts):
            return nest("and", map(expression, parts))
        case ast.BoolOp(op=ast.Or(), values=parts):
            return nest("or", map(expression, parts))
        case ast.Compare(left=first, ops=ops, comparators=others):
            # Python defines a < b < c as a < b and b < c.
            items = [expression(x) for x in (first, *others)]
            tests = zip(items, ops, items[1:])
            return nest("and", [f"(.cmp {a} .{COMPARE[type(op)]} {b})" for a, op, b in tests])
        case ast.IfExp(test=test, body=a, orelse=b):
            return f"(.ite {expression(test)} {expression(a)} {expression(b)})"
    raise ValueError(f"no Lean copy for {ast.unparse(node)}")


def statement(node, indent):
    match node:
        case ast.Assign(targets=[ast.Name(id=name)], value=value):
            return f'.assign "{name}" {expression(value)}'
        case ast.AugAssign(target=ast.Name(id=name) as target, op=op, value=value):
            return f'.assign "{name}" {expression(ast.BinOp(target, op, value))}'
        case ast.Return(value=value):
            return f".ret {expression(value)}"
        case ast.If(test=test, body=yes, orelse=no):
            return f".ite {expression(test)} {block(yes, indent)} {block(no, indent)}"
    raise ValueError(f"no Lean copy for {ast.unparse(node)}")


def block(nodes, indent=""):
    """Write one statement per line, indented like the Python code."""
    inner = indent + "  "
    lines = [f"\n{inner}{statement(node, inner)}" for node in nodes]
    return f"[{','.join(lines)}\n{indent}]" if lines else "[]"


def clauses(contract):
    """Write one clause per line."""
    lines = [f"\n  {nest('implies', map(expression, sides))}" for sides in contract]
    return f"[{','.join(lines)}\n]" if lines else "[]"
