/-! # 第8章 解答例 -/

namespace Solution.Ch08

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

theorem double_eq (n : Nat) : double n = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show double k + 2 = 2 * (k + 1)
    omega

def myAppend {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

def myLength {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

theorem ex8_1 {α : Type} (x : α) (xs : List α) : myLength (x :: xs) = myLength xs + 1 := by
  rfl     -- 定義の2行目そのもの

theorem myAppend_assoc {α : Type} (xs ys zs : List α) :
    myAppend (myAppend xs ys) zs = myAppend xs (myAppend ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show x :: myAppend (myAppend xs ys) zs = x :: myAppend xs (myAppend ys zs)
    rw [ih]

theorem myLength_myAppend {α : Type} (xs ys : List α) :
    myLength (myAppend xs ys) = myLength xs + myLength ys := by
  induction xs with
  | nil =>
    show myLength ys = 0 + myLength ys
    omega
  | cons x xs ih =>
    show myLength (myAppend xs ys) + 1 = (myLength xs + 1) + myLength ys
    omega

-- 帰納法を使わず、証明済みの定理を組み合わせるだけで解ける
theorem double_add (m n : Nat) : double (m + n) = double m + double n := by
  have h1 := double_eq (m + n)
  have h2 := double_eq m
  have h3 := double_eq n
  omega

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

-- omega は掛け算 k * (k + 1) などを「ひとかたまりの変数」として扱う。
-- 掛け算の展開を補題で用意してあげれば、残りは omega が片付ける。
theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1 + 1) + (k + 1 + 1) :=
      Nat.succ_mul k (k + 1 + 1)
    have h2 : k * (k + 1 + 1) = k * (k + 1) + k :=
      Nat.mul_succ k (k + 1)
    show 2 * ((k + 1) + sumTo k) = (k + 1) * (k + 1 + 1)
    omega

end Solution.Ch08
