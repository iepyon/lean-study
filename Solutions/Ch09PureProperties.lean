/-! # 第9章 解答例 -/

namespace Solution.Ch09

inductive PayMethod where
  | card | bank | cash
  deriving Repr, DecidableEq

def PayMethod.toCode : PayMethod → String
  | .card => "CARD"
  | .bank => "BANK"
  | .cash => "CASH"

def PayMethod.fromCode : String → Option PayMethod
  | "CARD" => some .card
  | "BANK" => some .bank
  | "CASH" => some .cash
  | _ => none

theorem PayMethod.fromCode_toCode (m : PayMethod) :
    PayMethod.fromCode m.toCode = some m := by
  cases m <;> rfl

def digitsOnly (s : List Char) : List Char := s.filter Char.isDigit

theorem digitsOnly_idem (s : List Char) : digitsOnly (digitsOnly s) = digitsOnly s := by
  simp [digitsOnly, List.filter_filter]

structure Line where
  price : Nat
  qty : Nat
  deriving Repr

def addTax (l : Line) : Line := { l with price := l.price * 110 / 100 }

def totalQty : List Line → Nat
  | [] => 0
  | l :: ls => l.qty + totalQty ls

theorem totalQty_addTax (ls : List Line) : totalQty (ls.map addTax) = totalQty ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    show l.qty + totalQty (ls.map addTax) = l.qty + totalQty ls
    rw [ih]

def goldPoints (amount : Nat) : Nat := amount / 100 * 2

theorem goldPoints_mono (a b : Nat) (h : a ≤ b) : goldPoints a ≤ goldPoints b := by
  unfold goldPoints
  omega

def capRate (r : Nat) : Nat := min r 50

def discounted (p r : Nat) : Nat := p * (100 - capRate r) / 100

theorem half_le_discounted (p r : Nat) : p / 2 ≤ discounted p r := by
  unfold discounted
  have h1 : 50 ≤ 100 - capRate r := by unfold capRate; omega
  have h2 : p * 50 ≤ p * (100 - capRate r) := Nat.mul_le_mul_left p h1
  have h3 : p * 50 / 100 ≤ p * (100 - capRate r) / 100 := Nat.div_le_div_right h2
  omega

def tax (p : Nat) : Nat := p * 10 / 100

theorem tax_split_le (a b : Nat) : tax a + tax b ≤ tax (a + b) := by
  unfold tax
  omega

theorem tax_split_diff (a b : Nat) : tax (a + b) ≤ tax a + tax b + 1 := by
  unfold tax
  omega

end Solution.Ch09
