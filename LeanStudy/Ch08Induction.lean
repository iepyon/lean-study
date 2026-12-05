/-!
# 第8章 帰納法

第5章では `zero + n = n` を例に、ドミノ倒しのような帰納法の雰囲気をつかんだ。
この章で、自分で使えるようにする。

## いつ帰納法を使うか

`rfl` や `omega` で済まないのは、たいてい **自分で再帰的に定義した関数** の性質を、
**すべての** 入力について示したいとき。再帰で定義したものは、帰納法で証明するのが基本。

## 帰納法の形

`induction n with` と書くと、ゴールが2つに分かれる。

| データ | 場合 | 示すこと |
|---|---|---|
| 自然数 `n` | `zero` | n = 0 のとき成り立つ（最初のドミノ） |
| | `succ k ih` | k で成り立つ（ih）なら、k + 1 でも成り立つ（次のドミノ） |
| リスト `xs` | `nil` | 空リスト `[]` のとき成り立つ |
| | `cons x xs ih` | xs で成り立つ（ih）なら、`x :: xs` でも成り立つ |

`ih` は induction hypothesis（帰納法の仮定）の略。**ih をどこで使うかが証明の山場** になる。

## 定番の進め方（3ステップ）

1. `induction ... with` で場合を分ける
2. 1つ進んだ側（`succ` や `cons`）は、`show` で関数の定義を1段だけ展開した形に書き直す
3. 展開した中に ih の左辺が現れるので、`rw [ih]` や `omega` で ih を使う

`show` は「ゴールを、計算上同じ別の形に書き直す」タクティク（第5章で使った）。
書き直した形が本当に同じでなければ、Lean がエラーで教えてくれる。
-/

namespace Ch08

/-! ## 自然数の帰納法 -/

/-- 2倍する関数を、あえて再帰で定義する: double (n+1) = double n + 2 -/
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

theorem double_eq (n : Nat) : double n = 2 * n := by
  induction n with
  | zero =>
    -- 【前】 ⊢ double 0 = 2 * 0
    rfl
    -- double 0 は定義から 0。2 * 0 も 0。計算すれば同じ
  | succ k ih =>
    -- 【前】 ih : double k = 2 * k  ⊢ double (k + 1) = 2 * (k + 1)
    show double k + 2 = 2 * (k + 1)
    -- 【後】 ⊢ double k + 2 = 2 * (k + 1)   （定義の2行目で double (k+1) を展開した）
    omega
    -- omega は仮定 ih も自動で使う。double k を 2 * k に置き換えれば、
    -- 2 * k + 2 = 2 * (k + 1) は計算で正しいので完了

/-! ## リストの帰納法 -/

/-- リストの連結を自作する（`++` と同じもの） -/
def myAppend {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

/-- リストの長さを自作する -/
def myLength {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

/-- 左に空リストをつなげる場合は、定義の1行目そのものなので rfl で済む -/
theorem nil_myAppend {α : Type} (xs : List α) : myAppend [] xs = xs := rfl

/-- 右に空リストをつなげる場合は、定義が使えないので帰納法が要る（第5章の zero_add と同じ状況） -/
theorem myAppend_nil {α : Type} (xs : List α) : myAppend xs [] = xs := by
  induction xs with
  | nil =>
    -- 【前】 ⊢ myAppend [] [] = []
    rfl
  | cons x xs ih =>
    -- 【前】 ih : myAppend xs [] = xs  ⊢ myAppend (x :: xs) [] = x :: xs
    show x :: myAppend xs [] = x :: xs
    -- 【後】 ⊢ x :: myAppend xs [] = x :: xs   （定義の2行目で展開した）
    rw [ih]
    -- 【後】 ⊢ x :: xs = x :: xs → 両辺が同じなので完了

/-! ## 演習

易しい順に並んでいる。上の「定番の3ステップ」をなぞれば解ける。 -/

/-- 演習8-1: 1つ要素を足すと長さは1増える（帰納法は要らない。定義を見よう） -/
theorem ex8_1 {α : Type} (x : α) (xs : List α) : myLength (x :: xs) = myLength xs + 1 := by
  sorry

/-- 演習8-2: 連結したリストの長さ
(ヒント: xs について帰納法。
nil の場合: `show myLength ys = 0 + myLength ys` → omega
cons の場合: `show myLength (myAppend xs ys) + 1 = (myLength xs + 1) + myLength ys` → omega) -/
theorem myLength_myAppend {α : Type} (xs ys : List α) :
    myLength (myAppend xs ys) = myLength xs + myLength ys := by
  sorry

/-- 演習8-3: myAppend の結合法則（つなぐ順番を変えても同じ）
(ヒント: xs について帰納法。nil は rfl。
cons は `show x :: myAppend (myAppend xs ys) zs = x :: myAppend xs (myAppend ys zs)` → rw [ih]) -/
theorem myAppend_assoc {α : Type} (xs ys zs : List α) :
    myAppend (myAppend xs ys) zs = myAppend xs (myAppend ys zs) := by
  sorry

/-- 演習8-4: double は足し算と交換できる
(ヒント: 帰納法は要らない。証明済みの double_eq を3回使う。
`have h1 := double_eq (m + n)` と書くと、h1 : double (m + n) = 2 * (m + n) が仮定に加わる。
同じように m と n についても取り出してから omega) -/
theorem double_add (m n : Nat) : double (m + n) = double m + double n := by
  sorry

/-- 演習8-5 (発展): 0 から n までの和 -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

/-- ヒント: omega は掛け算 `k * (k + 1)` を「ひとかたまりの変数」として扱うので、
掛け算の展開を補題で用意してあげる必要がある。
`Nat.succ_mul : (n + 1) * m = n * m + m` と `Nat.mul_succ : n * (m + 1) = n * m + n` を
`have` で取り出してから omega。解答例も参考に。 -/
theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  sorry

end Ch08
