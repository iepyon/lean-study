/-!
# 第6章 命題と証明

Lean では **命題は型、証明はその型の値** として扱う（カリー＝ハワード対応）。

| 論理 | Lean の書き方 | 証明の作り方 |
|---|---|---|
| P ならば Q | `P → Q` | P の証明を受け取って Q の証明を返す関数 |
| P かつ Q | `P ∧ Q` | `⟨P の証明, Q の証明⟩` |
| P または Q | `P ∨ Q` | `Or.inl (P の証明)` か `Or.inr (Q の証明)` |
| P ではない | `¬P` | `P → False` |
| すべての x で P x | `∀ x, P x` | x を受け取って `P x` の証明を返す関数 |
| a と b は等しい | `a = b` | `rfl`（計算すれば同じ）など |

記号の入力: `→` は `\to`、`∧` は `\and`、`∨` は `\or`、`¬` は `\not`、`∀` は `\all`
-/

namespace Ch06

/-! ## 等式の証明 -/

#check (1 + 1 = 2 : Prop)              -- 命題そのもの

theorem one_plus_one : 1 + 1 = 2 := rfl   -- 第5章で定義からたどった 1 + 1 = 2

/-! ## Bool と Prop の違い

初心者がつまずきやすいので、先に整理しておく。

- `Bool` は計算結果の `true` / `false`。`==` や `&&` で作り、プログラムの `if` で使う
- `Prop` は命題（正しいかもしれないし、間違っているかもしれない主張）。`=` や `∧` で作り、証明の対象になる

`decide` タクティクは、計算で決められる命題を Bool の計算に置き換えて確かめる。 -/

#eval 2 + 2 == 4            -- true （Bool の計算）
#check 2 + 2 = 4            -- Prop （命題。#eval はできない）
example : 2 + 2 = 4 := by decide

/-! ## すべての (∀)

`∀ n, P n` は「どんな n についても P n」。その証明は
「n を受け取って P n の証明を返す関数」になる。
定理の引数に `(n : Nat)` と書くのも同じ意味。 -/

theorem add_zero_all : ∀ n : Nat, n + 0 = n :=
  fun n => show n + 0 = n from rfl

-- ∀ の証明は関数なので、具体的な値を渡すと、その値についての証明が得られる
example : 5 + 0 = 5 := add_zero_all 5

/-! ## 含意 = 関数 -/

theorem my_imp_self (p : Prop) : p → p :=
  fun hp => hp

/-! ## かつ (∧) -/

theorem my_and_swap (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩   -- h.1 : p,  h.2 : q

/-! ## または (∨) -/

theorem my_or_swap (p q : Prop) : p ∨ q → q ∨ p :=
  fun h =>
    match h with
    | Or.inl hp => Or.inr hp
    | Or.inr hq => Or.inl hq

/-! ## 否定 (¬) -/

theorem my_not_not_intro (p : Prop) : p → ¬¬p :=
  fun hp hnp => hnp hp     -- ¬¬p は (p → False) → False

/-!
## 演習

ここではタクティク (`by ...`) を使わず、項（関数や ⟨_, _⟩）で証明を書いてみよう。
-/

/-- 演習6-1: 三段論法 -/
theorem ex5_1 (p q r : Prop) : (p → q) → (q → r) → p → r := sorry

/-- 演習6-2 -/
theorem ex5_2 (p q : Prop) : p ∧ q → p := sorry

/-- 演習6-3 -/
theorem ex5_3 (p q : Prop) : p → p ∨ q := sorry

/-- 演習6-4: 場合分け (ヒント: `Or.elim`) -/
theorem ex5_4 (p q r : Prop) : p ∨ q → (p → r) → (q → r) → r := sorry

/-- 演習6-5: 対偶 -/
theorem ex5_5 (p q : Prop) : (p → q) → ¬q → ¬p := sorry

/-- 演習6-6 -/
theorem ex5_6 : 2 + 3 = 5 := sorry

end Ch06
