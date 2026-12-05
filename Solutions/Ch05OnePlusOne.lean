/-! # 第5章 解答例 -/

namespace Solution.Ch05

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr

open MyNat

def one   : MyNat := succ zero
def two   : MyNat := succ (succ zero)
def three : MyNat := succ (succ (succ zero))
def four  : MyNat := succ (succ (succ (succ zero)))

def MyNat.add : MyNat → MyNat → MyNat
  | n, zero => n
  | n, succ m => succ (MyNat.add n m)

instance : Add MyNat where
  add := MyNat.add

def MyNat.mul : MyNat → MyNat → MyNat
  | _, zero => zero
  | n, succ m => MyNat.mul n m + n

instance : Mul MyNat where
  mul := MyNat.mul

theorem zero_add (n : MyNat) : zero + n = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show succ (zero + m) = succ m
    rw [ih]

theorem two_add_two : two + two = four := rfl

theorem one_add_two_step : one + two = three := by
  show succ zero + succ (succ zero) = succ (succ (succ zero))
  show succ (succ zero + succ zero) = succ (succ (succ zero))       -- ルール2
  show succ (succ (succ zero + zero)) = succ (succ (succ zero))     -- ルール2
  show succ (succ (succ zero)) = succ (succ (succ zero))            -- ルール1
  rfl

theorem two_mul_two : two * two = four := rfl

theorem succ_add (n m : MyNat) : succ n + m = succ (n + m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show succ (succ n + k) = succ (succ (n + k))
    rw [ih]

theorem add_comm (n m : MyNat) : n + m = m + n := by
  induction m with
  | zero =>
    show n = zero + n
    rw [zero_add]
  | succ k ih =>
    show succ (n + k) = succ k + n
    rw [succ_add, ih]

end Solution.Ch05
