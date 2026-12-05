/-! # 第7章 解答例 -/

namespace Solution.Ch07

theorem ex6_1 (p q : Prop) : (p → q) → ¬q → ¬p := by
  intro hpq hnq hp
  exact hnq (hpq hp)

theorem ex6_2 (p q r : Prop) : p ∧ (q ∧ r) → (p ∧ q) ∧ r := by
  intro h
  cases h with
  | intro hp hqr =>
    cases hqr with
    | intro hq hr =>
      exact ⟨⟨hp, hq⟩, hr⟩

-- `rw [h, hb]` で `2 * 3 = 6` まで書き換える方法もある
theorem ex6_3 (a b : Nat) (h : a = 2 * b) (hb : b = 3) : a = 6 := by
  omega

theorem ex6_4 (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  rw [List.length_append]
  omega

theorem ex6_5 (n : Nat) (h : n > 5) : n ≠ 3 := by
  omega

theorem ex6_6 (p q r : Prop) : (p ∨ q) ∧ r → (p ∧ r) ∨ (q ∧ r) := by
  intro h
  cases h with
  | intro hpq hr =>
    cases hpq with
    | inl hp => exact Or.inl ⟨hp, hr⟩
    | inr hq => exact Or.inr ⟨hq, hr⟩

end Solution.Ch07
