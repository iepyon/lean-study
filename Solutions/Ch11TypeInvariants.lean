/-! # 第11章 解答例 -/

namespace Solution.Ch11

structure Stock where
  onHand : Nat
  reserved : Nat
  inv : reserved ≤ onHand

abbrev Percent := { n : Nat // n ≤ 100 }

def fifty : Percent := ⟨50, by decide⟩

def Percent.addClamp (a b : Percent) : Percent :=
  ⟨min (a.val + b.val) 100, Nat.min_le_right (a.val + b.val) 100⟩

#eval (Percent.addClamp fifty fifty).val   -- 100

def Stock.release (s : Stock) (n : Nat) : Option Stock :=
  if h : n ≤ s.reserved then
    some { onHand := s.onHand
           reserved := s.reserved - n
           inv := by have := s.inv; omega }
  else
    none

def Stock.ship (s : Stock) (n : Nat) : Option Stock :=
  if h : n ≤ s.reserved then
    some { onHand := s.onHand - n
           reserved := s.reserved - n
           inv := by have := s.inv; omega }
  else
    none

def safeHead (xs : List Nat) (h : xs ≠ []) : Nat :=
  match xs, h with
  | [], h => absurd rfl h
  | x :: _, _ => x

#eval safeHead [7, 8, 9] (by simp)   -- 7

end Solution.Ch11
