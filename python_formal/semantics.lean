/-!
The meaning of each Python construct that the front end accepts. Every exported proof carries
this text unchanged. The result `none` marks code outside the language, such as a wrong type or
a name without a value.
-/
namespace Py

/-- Integers have no size limit. Booleans are not integers here. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)

inductive Cmp where
  | eq | ne | lt | le | gt | ge

inductive Expr where
  | int (n : Int)
  | bool (b : Bool)
  | name (x : String)
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | cmp (a : Expr) (op : Cmp) (b : Expr)
  | not (a : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | ite (cond yes no : Expr)
  | implies (a b : Expr)

inductive Stmt where
  | assign (x : String) (e : Expr)
  | ret (e : Expr)
  | ite (cond : Expr) (yes no : List Stmt)

/-- The value of each name at one point of the program. -/
abbrev Env := String → Option Val

def Env.empty : Env := fun _ => none

def Env.set (env : Env) (x : String) (v : Val) : Env :=
  fun y => if y = x then some v else env y

def negate : Option Val → Option Val
  | some (.int n) => some (.int (-n))
  | _ => none

/-- Operate on two integers. -/
def ints (f : Int → Int → Val) : Option Val → Option Val → Option Val
  | some (.int m), some (.int n) => some (f m n)
  | _, _ => none

def Cmp.holds : Cmp → Int → Int → Bool
  | .eq, m, n => m = n
  | .ne, m, n => m ≠ n
  | .lt, m, n => m < n
  | .le, m, n => m ≤ n
  | .gt, m, n => m > n
  | .ge, m, n => m ≥ n

/-- Only values of the same type compare, and Booleans have no order. -/
def compare (op : Cmp) : Option Val → Option Val → Option Val
  | some (.bool s), some (.bool t) => match op with
    | .eq => some (.bool (s = t))
    | .ne => some (.bool (s ≠ t))
    | _ => none
  | a, b => ints (fun m n => .bool (op.holds m n)) a b

/-- Choose by a Boolean. The other choice does not matter, not even if it has no value. -/
def test {α} (cond : Option Val) (yes no : Option α) : Option α :=
  match cond with
  | some (.bool b) => if b then yes else no
  | _ => none

def opposite (a : Option Val) : Option Val := test a (some (.bool false)) (some (.bool true))
def both (a b : Option Val) : Option Val := test a b (some (.bool false))
def either (a b : Option Val) : Option Val := test a (some (.bool true)) b
/-- The arrow of a contract clause. Python has no such operator. -/
def arrow (a b : Option Val) : Option Val := test a b (some (.bool true))

def Expr.eval (env : Env) : Expr → Option Val
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .name x => env x
  | .neg a => negate (a.eval env)
  | .add a b => ints (fun m n => .int (m + n)) (a.eval env) (b.eval env)
  | .sub a b => ints (fun m n => .int (m - n)) (a.eval env) (b.eval env)
  | .cmp a op b => compare op (a.eval env) (b.eval env)
  | .not a => opposite (a.eval env)
  | .and a b => both (a.eval env) (b.eval env)
  | .or a b => either (a.eval env) (b.eval env)
  | .ite cond yes no => test (cond.eval env) (yes.eval env) (no.eval env)
  | .implies a b => arrow (a.eval env) (b.eval env)

/-- A statement either leaves values for the code that follows or returns. -/
inductive Step where
  | next (env : Env)
  | ret (v : Val)

/-- Go on with the code that follows, unless there is already a result. -/
def andThen : Option Step → (Env → Option Step) → Option Step
  | some (.next env), rest => rest env
  | some (.ret v), _ => some (.ret v)
  | none, _ => none

mutual
def Stmt.run (env : Env) : Stmt → Option Step
  | .assign x e => (e.eval env).map fun v => .next (env.set x v)
  | .ret e => (e.eval env).map .ret
  | .ite cond yes no => test (cond.eval env) (run yes env) (run no env)

/-- Run statements from top to bottom until one returns. -/
def run : List Stmt → Env → Option Step
  | [], env => some (.next env)
  | s :: rest, env => andThen (s.run env) (run rest)
end

/-- Every clause evaluates to true. -/
def all (env : Env) : List Expr → Prop
  | [] => True
  | c :: rest => c.eval env = some (.bool true) ∧ all env rest

-- The rest only helps the proofs. Lean checks it, so it needs no review.
section
variable (s t u : Bool) (m n : Int) (v : Val) (a b env : Env) (rest : Env → Option Step)

/-- The values after an `if`. -/
def Env.join (s : Bool) (a b : Env) : Env := fun x => test (some (.bool s)) (a x) (b x)

/-- A return that comes before the code that follows. -/
def early (s : Bool) (v : Val) (x : Option Step) : Option Step :=
  test (some (.bool s)) (some (.ret v)) x

/-- The same, once the code that follows is known to leave values. -/
def goesOn := early

theorem get_set (x y v) : (env.set x v) y = bif y == x then some v else env y := by
  simp [Env.set, Bool.cond_eq_ite]
theorem get_join (x) : (a.join s b) x = test (some (.bool s)) (a x) (b x) := rfl
theorem negate_int : negate (some (.int n)) = some (.int (-n)) := rfl
theorem ints_int (f) : ints f (some (.int m)) (some (.int n)) = some (f m n) := rfl
theorem compare_int (op) :
    compare op (some (.int m)) (some (.int n)) = some (.bool (op.holds m n)) := rfl
theorem compare_eq : compare .eq (some (.bool s)) (some (.bool t)) =
    some (.bool (s = true ↔ t = true)) := by cases s <;> cases t <;> rfl
theorem compare_ne : compare .ne (some (.bool s)) (some (.bool t)) =
    some (.bool (¬ (s = true ↔ t = true))) := by cases s <;> cases t <;> rfl
theorem opposite_bool : opposite (some (.bool s)) = some (.bool (¬ s = true)) := by
  cases s <;> rfl
theorem both_bool : both (some (.bool s)) (some (.bool t)) =
    some (.bool (s = true ∧ t = true)) := by cases s <;> cases t <;> rfl
theorem either_bool : either (some (.bool s)) (some (.bool t)) =
    some (.bool (s = true ∨ t = true)) := by cases s <;> cases t <;> rfl
theorem arrow_bool : arrow (some (.bool s)) (some (.bool t)) =
    some (.bool (s = true → t = true)) := by cases s <;> cases t <;> rfl
theorem test_same (x : Option Val) : test (some (.bool s)) x x = x := by cases s <;> rfl
theorem test_int : test (some (.bool s)) (some (Val.int m)) (some (.int n)) =
    some (.int (if s = true then m else n)) := by cases s <;> rfl
theorem test_bool : test (some (.bool s)) (some (Val.bool t)) (some (.bool u)) =
    some (.bool ((s = true ∧ t = true) ∨ (¬ s = true ∧ u = true))) := by
  cases s <;> cases t <;> cases u <;> rfl
theorem same_or (c p : Prop) : ((c ∧ p) ∨ (¬ c ∧ p)) = p := by by_cases c <;> simp_all
theorem test_next : test (some (.bool s)) (some (Step.next a)) (some (.next b)) =
    some (.next (a.join s b)) := by cases s <;> rfl
theorem some_map {α β} (f : α → β) (x : α) : (some x).map f = some (f x) := rfl
theorem next_andThen : andThen (some (.next env)) rest = rest env := rfl
theorem ret_andThen : andThen (some (.ret v)) rest = some (.ret v) := rfl

-- The returns of a block come first, in order. An `if` waits until each block is known to go on
-- or to end in a return.
theorem ret_test (x) : test (some (.bool s)) (some (.ret v)) x = early s v x := rfl
theorem early_next : early s v (some (.next a)) = goesOn s v (some (.next a)) := rfl
theorem early_goesOn (w x) : early s v (goesOn t w x) = goesOn s v (goesOn t w x) := rfl
theorem goesOn_andThen (x) : andThen (goesOn s v x) rest = early s v (andThen x rest) := by
  cases s <;> rfl
theorem goesOn_test (x y) : test (some (.bool s)) (goesOn t v x) y =
    early (s = true ∧ t = true) v (test (some (.bool s)) x y) := by
  cases s <;> cases t <;> rfl
theorem next_ret : test (some (.bool s)) (some (.next a)) (some (.ret v)) =
    early (¬ s = true) v (some (.next a)) := by cases s <;> rfl
theorem next_goesOn (x) : test (some (.bool s)) (some (.next a)) (goesOn t v x) =
    early (¬ s = true ∧ t = true) v (test (some (.bool s)) (some (.next a)) x) := by
  cases s <;> cases t <;> rfl
theorem early_same : early s v (some (.ret v)) = some (.ret v) := by cases s <;> rfl
theorem early_int : early s (.int m) (some (.ret (.int n))) =
    some (.ret (.int (if s = true then m else n))) := by cases s <;> rfl
theorem early_bool : early s (.bool t) (some (.ret (.bool u))) =
    some (.ret (.bool ((s = true ∧ t = true) ∨ (¬ s = true ∧ u = true)))) := by
  cases s <;> cases t <;> cases u <;> rfl
theorem all_none : all env [] = True := rfl
theorem all_one (c) : all env [c] = (c.eval env = some (.bool true)) := by simp [all]
theorem all_more (c d l) : all env (c :: d :: l) =
    (c.eval env = some (.bool true) ∧ all env (d :: l)) := rfl
theorem true_true : (true = true) = True := by simp
theorem holds : (some (Val.bool s) = some (.bool true)) = (s = true) := by simp
end

end Py
