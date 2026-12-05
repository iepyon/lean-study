/-!
# 第8章 帰納法

第5章では `zero + n = n` を例に、ドミノ倒しのような帰納法の雰囲気をつかんだ。
この章で本格的に使えるようにする。

再帰で定義した関数の性質は、**帰納法**（`induction`）で証明する。
- 自然数: `zero`（0 の場合）と `succ k ih`（k で成り立つ ⇒ k+1 で成り立つ）
- リスト: `nil`（空リスト）と `cons x xs ih`（xs で成り立つ ⇒ x :: xs で成り立つ）

`ih`（帰納法の仮定, induction hypothesis）をどこで使うかが証明のポイント。

`show` は「ゴールを定義どおりに展開した形」で書き直すタクティク。
再帰関数の1ステップ分を手で展開したいときに使う。
-/

namespace Ch08

/-! ## 自然数の帰納法 -/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

theorem double_eq (n : Nat) : double n = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show double k + 2 = 2 * (k + 1)   -- double (k+1) を1段展開
    omega                             -- ih : double k = 2 * k を使って解く

/-! ## リストの帰納法 -/

def myAppend {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

def myLength {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

theorem myAppend_nil {α : Type} (xs : List α) : myAppend xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show x :: myAppend xs [] = x :: xs
    rw [ih]

/-! ## 演習 -/

/-- 演習8-1: myAppend の結合法則 -/
theorem myAppend_assoc {α : Type} (xs ys zs : List α) :
    myAppend (myAppend xs ys) zs = myAppend xs (myAppend ys zs) := by
  sorry

/-- 演習8-2: 連結したリストの長さ -/
theorem myLength_myAppend {α : Type} (xs ys : List α) :
    myLength (myAppend xs ys) = myLength xs + myLength ys := by
  sorry

/-- 演習8-3: double は足し算と交換できる (ヒント: `double_eq` を使う) -/
theorem double_add (m n : Nat) : double (m + n) = double m + double n := by
  sorry

/-- 演習8-4 (発展): 0 から n までの和 -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

/-- ヒント: 両辺を2倍した形なら掛け算が1回で済む。
`Nat.mul_succ` や `Nat.succ_mul` などの補題を調べてみよう。 -/
theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  sorry

end Ch08
