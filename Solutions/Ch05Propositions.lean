/-! # 第5章 解答例 -/

namespace Solution.Ch05

theorem ex5_1 (p q r : Prop) : (p → q) → (q → r) → p → r :=
  fun hpq hqr hp => hqr (hpq hp)

theorem ex5_2 (p q : Prop) : p ∧ q → p :=
  fun h => h.1

theorem ex5_3 (p q : Prop) : p → p ∨ q :=
  fun hp => Or.inl hp

theorem ex5_4 (p q r : Prop) : p ∨ q → (p → r) → (q → r) → r :=
  fun h hpr hqr => Or.elim h hpr hqr

theorem ex5_5 (p q : Prop) : (p → q) → ¬q → ¬p :=
  fun hpq hnq hp => hnq (hpq hp)

theorem ex5_6 : 2 + 3 = 5 := rfl

end Solution.Ch05
