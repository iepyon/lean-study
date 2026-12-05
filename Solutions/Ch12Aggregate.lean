/-! # 第12章 解答例 -/

namespace Solution.Ch12

structure Inventory where
  onHand : Nat
  reserved : Nat
  deriving Repr

abbrev Inventory.Inv (s : Inventory) : Prop := s.reserved ≤ s.onHand

inductive Cmd where
  | receive (n : Nat)
  | reserve (n : Nat)
  | release (n : Nat)
  | ship (n : Nat)
  deriving Repr

def Inventory.apply (s : Inventory) : Cmd → Inventory
  | .receive n => { s with onHand := s.onHand + n }
  | .reserve n =>
    if s.reserved + n ≤ s.onHand then { s with reserved := s.reserved + n } else s
  | .release n =>
    if n ≤ s.reserved then { s with reserved := s.reserved - n } else s
  | .ship n =>
    if n ≤ s.reserved then ⟨s.onHand - n, s.reserved - n⟩ else s

theorem reserve_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.reserve n)).Inv := by
  show (if s.reserved + n ≤ s.onHand then { s with reserved := s.reserved + n } else s).Inv
  split
  next hc => exact hc
  next => exact h

theorem receive_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.receive n)).Inv := by
  have h' : s.reserved ≤ s.onHand := h
  show s.reserved ≤ s.onHand + n
  omega

theorem release_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.release n)).Inv := by
  have h' : s.reserved ≤ s.onHand := h
  show (if n ≤ s.reserved then { s with reserved := s.reserved - n } else s).Inv
  split
  next =>
    show s.reserved - n ≤ s.onHand
    omega
  next => exact h

theorem ship_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.ship n)).Inv := by
  have h' : s.reserved ≤ s.onHand := h
  show (if n ≤ s.reserved then Inventory.mk (s.onHand - n) (s.reserved - n) else s).Inv
  split
  next =>
    show s.reserved - n ≤ s.onHand - n
    omega
  next => exact h

theorem apply_inv (s : Inventory) (c : Cmd) (h : s.Inv) :
    (s.apply c).Inv := by
  cases c with
  | receive n => exact receive_inv s n h
  | reserve n => exact reserve_inv s n h
  | release n => exact release_inv s n h
  | ship n => exact ship_inv s n h

/- 演習12-5 の答え: 条件を消すと reserve_inv が証明できなくなり、
   それを使う apply_inv もエラーになる。バグがコンパイル時に見つかる。 -/

end Solution.Ch12
