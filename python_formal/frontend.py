"""Translate one restricted Python function and its contract into symbolic expressions."""

import ast
import re
from dataclasses import dataclass

import z3 as z


class Unsupported(ValueError):
    """The file is invalid or outside this dialect."""


def require(ok, message):
    if not ok:
        raise Unsupported(message)


def check_type(term, kind):
    # Print the term only on failure. The text can double in size with each update in a branch.
    if not (z.is_bool if kind == "bool" else z.is_int)(term):
        raise Unsupported(f"expected {kind} in {term}")
    return term


def symbol(name, annotation):
    require(
        isinstance(annotation, ast.Name) and annotation.id in ("bool", "int"),
        f"{name} needs an int or bool annotation",
    )
    return (z.Bool if annotation.id == "bool" else z.Int)(name)


def name_ok(name):
    return re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", name) and name != "result"


def conjunction(parts):
    if not parts:
        return z.BoolVal(True)
    return parts[0] if len(parts) == 1 else z.And(*parts)


def choose(test, a, b):
    """Leave the test out if it makes no difference."""
    return a if a.eq(b) else z.If(test, a, b)


def join(test, yes, no):
    """Merge the bindings of two branches. A name bound in only one of them is dropped."""
    env = {}
    for name in yes:
        if name in no:
            a, b = yes[name], no[name]
            require(a.sort() == b.sort(), f"both branches must give {name} the same type")
            env[name] = choose(test, a, b)
    return env


# These methods keep the order of the operands. Python's own operators swap a literal to the left.
CMP = {
    ast.Eq: z.ExprRef.__eq__,
    ast.NotEq: z.ExprRef.__ne__,
    ast.Lt: z.ArithRef.__lt__,
    ast.LtE: z.ArithRef.__le__,
    ast.Gt: z.ArithRef.__gt__,
    ast.GtE: z.ArithRef.__ge__,
}


def expression(node, env):
    """Translate total expressions without importing or running the source file."""

    def visit(part):
        return expression(part, env)

    if isinstance(node, ast.Name):
        require(node.id in env, f"unknown or unbound name: {node.id}")
        return env[node.id]
    if isinstance(node, ast.Constant):
        if type(node.value) is int:
            return z.IntVal(node.value)
        if type(node.value) is bool:
            return z.BoolVal(node.value)
    if isinstance(node, ast.BinOp) and type(node.op) in (ast.Add, ast.Sub):
        a, b = (check_type(visit(x), "int") for x in (node.left, node.right))
        return a + b if isinstance(node.op, ast.Add) else a - b
    if isinstance(node, ast.UnaryOp):
        if isinstance(node.op, ast.USub):
            return -check_type(visit(node.operand), "int")
        if isinstance(node.op, ast.Not):
            return z.Not(check_type(visit(node.operand), "bool"))
    if isinstance(node, ast.BoolOp):
        parts = [check_type(visit(x), "bool") for x in node.values]
        return (z.And if isinstance(node.op, ast.And) else z.Or)(*parts)
    if isinstance(node, ast.Compare):
        left, tests = visit(node.left), []
        for op, item in zip(node.ops, node.comparators):
            right = visit(item)
            require(type(op) in CMP and left.sort() == right.sort(), "incompatible comparison")
            if not isinstance(op, (ast.Eq, ast.NotEq)):
                check_type(left, "int")
            tests.append(CMP[type(op)](left, right))
            left = right
        return conjunction(tests)
    if isinstance(node, ast.IfExp):
        cond = check_type(visit(node.test), "bool")
        a, b = visit(node.body), visit(node.orelse)
        require(a.sort() == b.sort(), "both branches must have the same type")
        return choose(cond, a, b)
    raise Unsupported(f"unsupported expression: {ast.unparse(node)}")


def sides(text):
    """Parse a clause. It has two sides if it contains an arrow."""
    # Drop the comment before looking for "=>". The dialect has no strings that could contain "#".
    parts = text.partition("#")[0].split("=>")
    require(len(parts) <= 2, "only one implication per clause is supported")
    return [ast.parse(part.strip(), mode="eval").body for part in parts]


def clause(parts, env):
    terms = [check_type(expression(part, env), "bool") for part in parts]
    return terms[0] if len(terms) == 1 else z.Implies(*terms)


@dataclass
class Program:
    """One function in two forms. Z3 reads the first group and Lean proves that both agree."""

    name: str
    args: dict
    result: z.ExprRef
    pre: z.BoolRef
    post: z.BoolRef
    body: z.ExprRef
    # The Python syntax. Each clause has one side, or two around an arrow.
    requires: list[list[ast.expr]]
    ensures: list[list[ast.expr]]
    code: list[ast.stmt]

    def spec(self, value: z.ExprRef) -> z.BoolRef:
        """Substitute the proposed result into every postcondition."""
        return z.substitute(self.post, (self.result, value))


def parse(source: bytes | str) -> Program:
    """Compile for syntax errors, then translate the AST without running the function."""
    # Compilation catches errors such as duplicate arguments that the AST alone accepts.
    compile(source, "<input>", "exec", dont_inherit=True)
    module = ast.parse(source)
    require(
        len(module.body) == 1 and isinstance(module.body[0], ast.FunctionDef),
        "expected a single function definition per file",
    )
    f = module.body[0]
    a = f.args
    require(
        name_ok(f.name)
        and a.args
        and not (
            f.decorator_list
            or a.defaults
            or a.posonlyargs
            or a.vararg
            or a.kwonlyargs
            or a.kwarg
            or getattr(f, "type_params", [])
        ),
        "use a plain def with explicit parameters",
    )
    args = {}
    for p in a.args:
        require(name_ok(p.arg), f"reserved or invalid name: {p.arg}")
        args[p.arg] = symbol("p_" + p.arg, p.annotation)
    result = symbol("r", f.returns)
    requires, ensures, pre, post = [], [], [], []
    doc = ast.get_docstring(f)
    require(doc, "missing contract in the docstring")
    for line in doc.splitlines():
        if not line.strip():
            continue
        kind, _, text = line.strip().partition(" ")
        require(kind in ("requires", "ensures"), f"unknown clause: {line}")
        parts = sides(text)
        if kind == "requires":
            requires.append(parts)
            pre.append(clause(parts, args))
        else:
            ensures.append(parts)
            post.append(clause(parts, {**args, "result": result}))
    require(ensures, "expected at least one ensures clause")
    require(len(f.body) >= 2, "missing implementation")

    def follow(stmts, env):
        """Give back the returns of a block with their conditions, and the bindings if it can go on.

        A block that cannot go on has a single return without conditions.
        """
        returns = []
        for stmt in stmts:
            # Dead code still matters to Python. A yield there would make this a generator.
            require(env is not None, f"unreachable code on line {stmt.lineno}")
            if isinstance(stmt, ast.Return):
                require(stmt.value is not None, "expected return with a value")
                returns.append(([], check_type(expression(stmt.value, env), f.returns.id)))
                env = None
            elif (
                isinstance(stmt, ast.Assign)
                and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
            ):
                key = stmt.targets[0].id
                require(name_ok(key), f"reserved or invalid name: {key}")
                # Build a new dict. The contract and the other branch keep the previous values.
                env = {**env, key: expression(stmt.value, env)}
            elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.target, ast.Name):
                # Integers are immutable, so x += y means exactly x = x + y.
                value = ast.BinOp(stmt.target, stmt.op, stmt.value)
                env = {**env, stmt.target.id: expression(value, env)}
            elif isinstance(stmt, ast.If):
                test = check_type(expression(stmt.test, env), "bool")
                yes, after = follow(stmt.body, env)
                no, env = follow(stmt.orelse, env)
                returns += [([test, *path], value) for path, value in yes]
                if after is None:
                    # The body always returns, so the test already excludes what comes next.
                    returns += no
                else:
                    returns += [([z.Not(test), *path], value) for path, value in no]
                    env = after if env is None else join(test, after, env)
            else:
                raise Unsupported(f"unsupported statement on line {stmt.lineno}")
        if env is None:
            # Nest the first return on the outside. The first path that holds decides the result.
            *early, (_, last) = returns
            for path, value in reversed(early):
                last = choose(conjunction(path), value, last)
            returns = [([], last)]
        return returns, env

    returns, env = follow(f.body[1:], args)
    require(env is None, "expected a return on every path")
    [(_, body)] = returns
    pre, post = conjunction(pre), conjunction(post)
    return Program(f.name, args, result, pre, post, body, requires, ensures, f.body[1:])
