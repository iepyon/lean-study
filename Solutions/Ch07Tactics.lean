/-! # 第7章 解答例

各行の後のコメントは、その時点のゴール（Infoview の ⊢ の右側）。 -/

namespace Solution.Ch07

-- 練習のため、使わない仮定もわざと置いている。その「未使用」の警告を出さない設定
set_option linter.unusedVariables false

theorem ex7_1 (p q : Prop) (hp : p) (hq : q) : q := by
  exact hq

theorem ex7_2 (p q : Prop) : p → q → q := by
  intro hp hq     -- ⊢ q
  exact hq

theorem ex7_3 (p q r : Prop) (hpq : p → q) (hqr : q → r) (hp : p) : r := by
  apply hqr       -- ⊢ q
  apply hpq       -- ⊢ p
  exact hp

theorem ex7_4 (p q : Prop) (hp : p) (hq : q) : q ∧ p := by
  constructor     -- ⊢ q  と  ⊢ p
  · exact hq
  · exact hp

theorem ex7_5 (p q : Prop) (hp : p) : p ∨ q := by
  left            -- ⊢ p
  exact hp

theorem ex7_6 (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  rw [h]          -- ⊢ b + 1 = b + 1 → 自動で完了

theorem ex7_7 (n : Nat) (h : n > 5) : n ≠ 3 := by
  omega

theorem ex7_8 (p q r : Prop) : p ∧ (q ∧ r) → (p ∧ q) ∧ r := by
  intro h                       -- h : p ∧ (q ∧ r)
  cases h with
  | intro hp hqr =>             -- hp : p,  hqr : q ∧ r
    cases hqr with
    | intro hq hr =>            -- hq : q,  hr : r
      constructor               -- ⊢ p ∧ q  と  ⊢ r
      · constructor             -- ⊢ p  と  ⊢ q
        · exact hp
        · exact hq
      · exact hr

theorem ex7_9 (p q : Prop) : (p → q) → ¬q → ¬p := by
  intro hpq hnq hp    -- hpq : p → q,  hnq : ¬q,  hp : p  ⊢ False
  exact hnq (hpq hp)  -- hpq hp : q を hnq に渡すと False

theorem ex7_10 (p q r : Prop) : (p ∨ q) ∧ r → (p ∧ r) ∨ (q ∧ r) := by
  intro h
  cases h with
  | intro hpq hr =>             -- hpq : p ∨ q,  hr : r
    cases hpq with
    | inl hp =>                 -- p の場合
      left                      -- ⊢ p ∧ r
      exact ⟨hp, hr⟩
    | inr hq =>                 -- q の場合
      right                     -- ⊢ q ∧ r
      exact ⟨hq, hr⟩

theorem ex7_11 (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  rw [List.length_append]       -- ⊢ xs.length + ys.length = ys.length + xs.length
  omega

end Solution.Ch07
