/-! # 第10章 解答例 -/

namespace Solution.Ch10

def sumSpec : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumSpec xs

def sumAcc (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => sumAcc (acc + x) xs

def sumFast (xs : List Nat) : Nat := sumAcc 0 xs

theorem sumAcc_eq (acc : Nat) (xs : List Nat) : sumAcc acc xs = acc + sumSpec xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have := ih (acc + x)
    show sumAcc (acc + x) xs = acc + (x + sumSpec xs)
    omega

theorem sumFast_correct (xs : List Nat) : sumFast xs = sumSpec xs := by
  have := sumAcc_eq 0 xs
  show sumAcc 0 xs = sumSpec xs
  omega

def revSpec {α : Type} : List α → List α
  | [] => []
  | x :: xs => revSpec xs ++ [x]

def revAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAcc (x :: acc) xs

theorem revAcc_eq {α : Type} (acc xs : List α) : revAcc acc xs = revSpec xs ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    show revAcc (x :: acc) xs = (revSpec xs ++ [x]) ++ acc
    rw [ih]
    simp

theorem sq_mod4_small : ∀ n, n < 20 → n * n % 4 = 0 ∨ n * n % 4 = 1 := by
  decide

end Solution.Ch10
