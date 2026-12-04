/-! # 第3章 解答例 -/

namespace Solution.Ch03

structure Point where
  x : Int
  y : Int
  deriving Repr

def Point.scale (k : Int) (p : Point) : Point := ⟨k * p.x, k * p.y⟩

#eval Point.scale 2 ⟨1, -3⟩    -- { x := 2, y := -6 }

def myLength {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

example : myLength [5, 6, 7] = 3 := rfl

def myReverse {α : Type} : List α → List α
  | [] => []
  | x :: xs => myReverse xs ++ [x]

example : myReverse [1, 2, 3] = [3, 2, 1] := rfl

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

example : fib 10 = 55 := rfl

def myFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: myFilter p xs else myFilter p xs

example : myFilter (· % 2 == 0) [1, 2, 3, 4] = [2, 4] := rfl

end Solution.Ch03
