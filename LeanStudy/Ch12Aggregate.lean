/-!
# 第12章 操作が不変条件を保つことを証明する

第11章は「値に証明を持たせる」方法だった。この章では、DDD の集約のように
**普通のデータ + 操作 + 不変条件** を分けて書き、
「どの操作も不変条件を壊さない」ことを定理として証明する。

テストは「この入力でこの操作をしたら大丈夫だった」を確かめる。
定理は「**どんな状態・どんな数量で** この操作をしても大丈夫」を保証する。
-/

namespace Ch12

structure Inventory where
  onHand : Nat      -- 実在庫
  reserved : Nat    -- 引当数
  deriving Repr

/-- 不変条件: 引当数は実在庫を超えない -/
abbrev Inventory.Inv (s : Inventory) : Prop := s.reserved ≤ s.onHand

inductive Cmd where
  | receive (n : Nat)   -- 入荷
  | reserve (n : Nat)   -- 引当
  | release (n : Nat)   -- 引当解除
  | ship (n : Nat)      -- 出荷
  deriving Repr

/-- コマンドを適用する。条件を満たさないコマンドは拒否して、状態を変えない -/
def Inventory.apply (s : Inventory) : Cmd → Inventory
  | .receive n => { s with onHand := s.onHand + n }
  | .reserve n =>
    if s.reserved + n ≤ s.onHand then { s with reserved := s.reserved + n } else s
  | .release n =>
    if n ≤ s.reserved then { s with reserved := s.reserved - n } else s
  | .ship n =>
    if n ≤ s.reserved then ⟨s.onHand - n, s.reserved - n⟩ else s

/-! ## テストで確かめる (いくつかの例だけ) -/

#eval (Inventory.mk 10 3).apply (.reserve 5)    -- { onHand := 10, reserved := 8 }
#eval (Inventory.mk 10 3).apply (.reserve 50)   -- 拒否されて変化なし
#eval (Inventory.mk 10 8).apply (.ship 8)       -- { onHand := 2, reserved := 0 }

/-! ## 証明で保証する (すべての状態と数量について)

証明の型:「s が不変条件を満たす → 操作後も満たす」

手順は第8章と同じ「展開してから使う」。

1. `show` で `apply` を1段展開した形をゴールに書く（中に `if` が現れる）
2. `split` で `if` の then 側と else 側の2つのゴールに分ける
3. `next 名前 =>` で、それぞれのゴールに進む。then 側では条件が成り立つことを
   仮定として使えるので、それに名前を付ける -/

theorem reserve_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.reserve n)).Inv := by
  -- 【前】 h : s.Inv  ⊢ (s.apply (.reserve n)).Inv
  show (if s.reserved + n ≤ s.onHand then { s with reserved := s.reserved + n } else s).Inv
  -- 【後】 apply を展開して if が見えるようになった
  split
  -- 【後】 ゴールが2つに分かれる
  --   then 側: 条件 s.reserved + n ≤ s.onHand が成り立つ場合
  --   else 側: 成り立たない場合
  next hc => exact hc
  -- then 側: hc : s.reserved + n ≤ s.onHand。引当後の状態の不変条件はまさにこれ
  next => exact h
  -- else 側: 拒否されて状態は s のまま。元の不変条件 h がそのまま使える

-- 最近の Lean には SMT 風の自動証明タクティク `grind` もある。
-- 上の証明は次の1行でも済む（自動化に頼る前に、手で書けるようにしておくと理解が深まる）
example (s : Inventory) (n : Nat) (h : s.Inv) : (s.apply (.reserve n)).Inv := by
  simp only [Inventory.apply]   -- apply を展開する（show を自分で書く代わり）
  grind                         -- 場合分けも計算も自動で

/-! ## 演習 -/

/-- 演習12-1: 入荷は不変条件を保つ
(ヒント: `show s.reserved ≤ s.onHand + n` と書いてから omega。
`h` を omega に見せるには `have h' : s.reserved ≤ s.onHand := h`) -/
theorem receive_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.receive n)).Inv := by
  sorry

/-- 演習12-2: 引当解除は不変条件を保つ -/
theorem release_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.release n)).Inv := by
  sorry

/-- 演習12-3: 出荷は不変条件を保つ -/
theorem ship_inv (s : Inventory) (n : Nat) (h : s.Inv) :
    (s.apply (.ship n)).Inv := by
  sorry

/-- 演習12-4: どのコマンドも不変条件を保つ (ヒント: `cases c with` で4通りに分ける) -/
theorem apply_inv (s : Inventory) (c : Cmd) (h : s.Inv) :
    (s.apply c).Inv := by
  sorry

/-! 演習12-5: わざとバグを入れてみよう。
`.reserve` の条件 `s.reserved + n ≤ s.onHand` を消したら、どの定理が証明できなくなるか？
（試したら元に戻すこと） -/

end Ch12
