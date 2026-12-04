/-! # 第1章 解答例 -/

namespace Solution.Ch01

def triple (n : Nat) : Nat := n * 3

example : triple 4 = 12 := rfl

def joinWithSpace (a b : String) : String := a ++ " " ++ b

#eval joinWithSpace "Hello" "Lean"   -- "Hello Lean"

def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

example : twice (· + 3) 10 = 16 := rfl

def myMax (a b : Nat) : Nat := if a < b then b else a

example : myMax 3 8 = 8 := rfl
example : myMax 9 2 = 9 := rfl

end Solution.Ch01
