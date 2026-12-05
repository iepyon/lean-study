/-! # 第6章 解答例 -/

namespace Solution.Ch06

-- 練習のため、使わない仮定もわざと置いている。その「未使用」の警告を出さない設定
set_option linter.unusedVariables false

theorem ex6_1 (p : Prop) (hp : p) : p := hp

theorem ex6_2 (p q : Prop) (hp : p) (hq : q) : q ∧ p := ⟨hq, hp⟩

theorem ex6_3 (p q : Prop) : p ∧ q → p :=
  fun h => h.1

theorem ex6_4 (p q : Prop) : q → p ∨ q :=
  fun hq => Or.inr hq             -- q は右側なので inr

theorem ex6_5 (p q r : Prop) : (p → q) → (q → r) → p → r :=
  fun hpq hqr hp => hqr (hpq hp)  -- hpq hp : q、それを hqr に渡すと r

theorem ex6_6 (p q r : Prop) : p ∨ q → (p → r) → (q → r) → r :=
  fun h hpr hqr =>
    match h with
    | Or.inl hp => hpr hp         -- p の場合は hpr を使う
    | Or.inr hq => hqr hq         -- q の場合は hqr を使う
-- 別解: `fun h hpr hqr => Or.elim h hpr hqr`

theorem ex6_7 (p q : Prop) : (p → q) → ¬q → ¬p :=
  fun hpq hnq hp => hnq (hpq hp)  -- hpq hp : q を hnq に渡すと False

theorem ex6_8 : 2 + 3 = 5 := rfl

end Solution.Ch06
