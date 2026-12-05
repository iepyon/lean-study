/-!
# 第10章 仕様と実装が一致することを証明する

速いコードは読みにくく、読みやすいコードは遅いことが多い。そこで
- **仕様**: 素直で、正しさが一目でわかる定義
- **実装**: 速いが、正しさが一目ではわからない定義
の2つを書き、「実装 = 仕様」を **すべての入力について** 証明する。

テストでは、仕様を「期待値を計算するオラクル」として使い、ランダムな入力で比べる
（差分テスト）。AWS は Cedar でこの組み合わせを実践している。
証明なら、ランダムでは引けない入力も含めて全部を一度に保証できる。
-/

namespace Ch10

/-! ## 例: リストの和 -/

/-- 仕様: 定義どおりの再帰 -/
def sumSpec : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumSpec xs

/-- 実装: 累積引数を使った末尾再帰 (長いリストでもスタックを消費しない) -/
def sumAcc (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => sumAcc (acc + x) xs

def sumFast (xs : List Nat) : Nat := sumAcc 0 xs

-- テスト: いくつかの入力で一致を確かめる
#eval (sumFast [1, 2, 3], sumSpec [1, 2, 3])   -- (6, 6)

/-! ## 有限の範囲なら全数検査もできる

`decide` は、範囲が有限なら全部の場合を計算で確かめる。
ただし「20 未満で成り立つ」ことは「すべての n で成り立つ」ことの証明にはならない。 -/

example : ∀ n, n < 20 → sumFast (List.replicate n 1) = n := by decide

/-! ## 帰納法の新しい道具: generalizing

`sumAcc acc xs` を帰納法で証明しようとすると困ったことが起きる。
1歩進むと累積引数が `acc` から `acc + x` に変わるのに、
普通の帰納法の仮定 `ih` は元の `acc` についてしか使えない。

`induction xs generalizing acc with` と書くと、ih が
「**どんな** acc についても成り立つ」形になり、`ih (acc + x)` のように好きな値で使える。
状態や累積引数が変わっていく再帰では、ほぼ必ずこれが必要になる（第13章でも使う）。

もう1つのコツは、証明したい定理（`sumFast xs = sumSpec xs`）を直接狙わず、
`acc` を含む **より一般的な補題** を先に証明すること。 -/

/-! ## 演習 -/

/-- 演習10-1: 累積引数つきの補題。主定理より一般的な形にするのがコツ。
(ヒント: `induction xs generalizing acc with`。cons の場合は
`have := ih (acc + x)` としてから omega) -/
theorem sumAcc_eq (acc : Nat) (xs : List Nat) : sumAcc acc xs = acc + sumSpec xs := by
  sorry

/-- 演習10-2: 実装は仕様と一致する (10-1 を使う) -/
theorem sumFast_correct (xs : List Nat) : sumFast xs = sumSpec xs := by
  sorry

/-- 仕様: 素直な反転 (`++` のせいで遅い) -/
def revSpec {α : Type} : List α → List α
  | [] => []
  | x :: xs => revSpec xs ++ [x]

/-- 実装: 累積引数で反転 (速い) -/
def revAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAcc (x :: acc) xs

/-- 演習10-3: 反転の実装と仕様の関係
(ヒント: cons の場合は `rw [ih]` のあと `simp` で結合法則を処理する) -/
theorem revAcc_eq {α : Type} (acc xs : List α) : revAcc acc xs = revSpec xs ++ acc := by
  sorry

/-- 演習10-4: 全数検査。20 未満のすべての n で、n * n を 4 で割った余りは 0 か 1
(ヒント: decide) -/
theorem sq_mod4_small : ∀ n, n < 20 → n * n % 4 = 0 ∨ n * n % 4 = 1 := by
  sorry

/-! 考えてみよう: 演習10-4 を「すべての n」に広げるには？
n を 2 で割った余りで場合分けすると、手で証明できる。
テスト（全数検査）と証明の違いがここに表れる。 -/

end Ch10
