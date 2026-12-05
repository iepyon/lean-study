import Solutions.Ch12Aggregate

/-! # 第13章 解答例 -/

namespace Solution.Ch13

open Solution.Ch12

def Inventory.run (s : Inventory) : List Cmd → Inventory
  | [] => s
  | c :: cs => Inventory.run (s.apply c) cs

theorem run_inv (s : Inventory) (cs : List Cmd) (h : s.Inv) :
    (Inventory.run s cs).Inv := by
  induction cs generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih (s.apply c) (apply_inv s c h)

theorem run_append (s : Inventory) (cs ds : List Cmd) :
    Inventory.run s (cs ++ ds) = Inventory.run (Inventory.run s cs) ds := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (s.apply c)

def Inventory.available (s : Inventory) : Nat := s.onHand - s.reserved

theorem ship_available (s : Inventory) (n : Nat) (h : s.Inv) :
    Inventory.available (s.apply (.ship n)) = Inventory.available s := by
  have h' : s.reserved ≤ s.onHand := h
  show Inventory.available
      (if n ≤ s.reserved then Inventory.mk (s.onHand - n) (s.reserved - n) else s)
    = s.onHand - s.reserved
  split
  next =>
    show (s.onHand - n) - (s.reserved - n) = s.onHand - s.reserved
    omega
  next => rfl

end Solution.Ch13
