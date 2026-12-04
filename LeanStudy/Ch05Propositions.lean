/-!
# 第5章 命題と証明

Lean では **命題は型、証明はその型の値** として扱う（カリー＝ハワード対応）。

| 論理 | Lean の書き方 | 証明の作り方 |
|---|---|---|
| P ならば Q | `P → Q` | P の証明を受け取って Q の証明を返す関数 |
| P かつ Q | `P ∧ Q` | `⟨P の証明, Q の証明⟩` |
| P または Q | `P ∨ Q` | `Or.inl (P の証明)` か `Or.inr (Q の証明)` |
| P ではない | `¬P` | `P → False` |

記号の入力: `→` は `\to`、`∧` は `\and`、`∨` は `\or`、`¬` は `\not`
-/

namespace Ch05

/-! ## 等式の証明 -/

#check (1 + 1 = 2 : Prop)              -- 命題そのもの

theorem one_plus_one : 1 + 1 = 2 := rfl   -- rfl: 計算すれば両辺が同じ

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

/-- 演習5-1: 三段論法 -/
theorem ex5_1 (p q r : Prop) : (p → q) → (q → r) → p → r := sorry

/-- 演習5-2 -/
theorem ex5_2 (p q : Prop) : p ∧ q → p := sorry

/-- 演習5-3 -/
theorem ex5_3 (p q : Prop) : p → p ∨ q := sorry

/-- 演習5-4: 場合分け (ヒント: `Or.elim`) -/
theorem ex5_4 (p q r : Prop) : p ∨ q → (p → r) → (q → r) → r := sorry

/-- 演習5-5: 対偶 -/
theorem ex5_5 (p q : Prop) : (p → q) → ¬q → ¬p := sorry

/-- 演習5-6 -/
theorem ex5_6 : 2 + 3 = 5 := sorry

end Ch05
