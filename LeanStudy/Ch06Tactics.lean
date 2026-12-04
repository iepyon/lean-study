/-!
# 第6章 タクティク

`by` の後にタクティク（証明の手順）を並べると、ゴールを少しずつ変形して証明できる。
Infoview に現在のゴール（`⊢` の右側）と使える仮定が表示されるので、
1行ずつカーソルを動かして変化を観察しよう。

| タクティク | 効果 |
|---|---|
| `intro h` | ゴール `P → Q` の P を仮定 `h` に移す |
| `exact e` | 項 `e` でゴールをそのまま閉じる |
| `apply f` | `f : A → G` を使い、ゴール `G` を `A` に変える |
| `constructor` | `P ∧ Q` を P と Q の2つのゴールに分ける |
| `cases h with ...` | 仮定 `h : P ∨ Q` や `P ∧ Q` を場合分け・分解する |
| `rw [h]` | 等式 `h : a = b` でゴール中の a を b に書き換える |
| `simp` | 既知の補題で式を簡約する |
| `omega` | 自然数・整数の線形な等式・不等式を自動で証明する |
| `decide` | 有限の計算で決まる命題を判定する |
-/

namespace Ch06

theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq =>
    constructor
    · exact hq
    · exact hp

theorem or_swap (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

theorem imp_trans (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr     -- ゴール r が q に変わる
  apply hpq     -- ゴール q が p に変わる
  exact hp

theorem rw_example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]

theorem simp_example (xs : List Nat) : (xs ++ []).length = xs.length := by
  simp

theorem omega_example (x y : Nat) (h : x < y) : x + 1 ≤ y := by
  omega

theorem decide_example : 7 * 6 = 42 := by
  decide

/-! ## 演習

すべて `by` から始めるタクティク証明で書いてみよう。 -/

/-- 演習6-1: 対偶 (第5章と同じ命題をタクティクで) -/
theorem ex6_1 (p q : Prop) : (p → q) → ¬q → ¬p := by
  sorry

/-- 演習6-2: ∧ の組み替え -/
theorem ex6_2 (p q r : Prop) : p ∧ (q ∧ r) → (p ∧ q) ∧ r := by
  sorry

/-- 演習6-3: `rw` を使ってみよう (うまくいかなければ `omega` でもよい) -/
theorem ex6_3 (a b : Nat) (h : a = 2 * b) (hb : b = 3) : a = 6 := by
  sorry

/-- 演習6-4: ヒント `List.length_append` -/
theorem ex6_4 (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  sorry

/-- 演習6-5 -/
theorem ex6_5 (n : Nat) (h : n > 5) : n ≠ 3 := by
  sorry

/-- 演習6-6: ∨ と ∧ -/
theorem ex6_6 (p q r : Prop) : (p ∨ q) ∧ r → (p ∧ r) ∨ (q ∧ r) := by
  sorry

end Ch06
