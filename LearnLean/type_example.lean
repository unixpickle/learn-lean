/- Define some constants. -/

def m : Nat := 1       -- m is a natural number
def n : Nat := 0
def b1 : Bool := true  -- b1 is a Boolean
def b2 : Bool := false

/- Check their types. -/

#check m
#check n
#check n + 0
#check m * (n + 0)
#check b1
-- "&&" is the Boolean and
#check b1 && b2
-- Boolean or
#check b1 || b2
-- Boolean "true"
#check true
#check Nat -> Nat

/- Evaluate -/

#eval 5 * 4
#eval m + 2
#eval b1 && b2

#eval (fun n => Nat.succ n) 3

def double (x : Nat) : Nat :=
  x + x

def cons (a : α) (as : List α) : List α :=
  List.cons a as

#check cons
#check cons Nat
#check cons Bool
#check cons

universe u
def ident {α : Type u} (x : α) := x
def identType {α : Type u} (_ : α): Type u := α

-- gives back Type 0
#check identType (3+2)

-- gives back Type 1 instead of Type 0
#check identType (fun (x : Nat) => Fin x)
