import LeanStudy.Ch12Aggregate

/-!
# 第13章 どんな順番の操作列でも不変条件が保たれる

単体テストは「この順番で操作したら大丈夫だった」しか言えない。
操作の組み合わせは無限にあるので、テストでは全部を試せない。

Lean では、操作列（コマンドのリスト）に対する **帰納法** で
「どんな長さ・どんな順番の操作列でも不変条件が保たれる」ことを証明できる。

この章は第12章の定義（`Inventory`, `Cmd`, `apply`, `apply_inv`）を `import` して使う。
-/

namespace Ch13

-- 第12章の定義は Ch12 という名前の箱に入っている。open すると Ch12. を付けずに使える
open Ch12

/-- コマンド列を先頭から順に適用する -/
def Inventory.run (s : Inventory) : List Cmd → Inventory
  | [] => s
  | c :: cs => Inventory.run (s.apply c) cs

/-! ## テスト: 具体的な操作列で確かめる -/

#eval Inventory.run ⟨0, 0⟩ [.receive 10, .reserve 4, .ship 3, .reserve 100, .release 1]
-- { onHand := 7, reserved := 0 }

/-- `decide` は具体的な値なら計算で真偽を判定する。これは「テスト」に近い -/
example : (Inventory.run ⟨5, 0⟩ [.reserve 3, .ship 2, .receive 4]).Inv := by decide

/-! ## 証明: すべての操作列について

`generalizing s` は第10章で学んだ指定。帰納法の仮定 ih を、どんな状態 s についても使えるようにする。
操作を1つ適用すると状態が変わるので、これがないと ih が使えない。 -/

/-- 演習13-1: どんな操作列でも不変条件が保たれる (この章の主定理)
(ヒント: `induction cs generalizing s with`。cons の場合は
`ih (s.apply c) (apply_inv s c h)` が使える) -/
theorem run_inv (s : Inventory) (cs : List Cmd) (h : s.Inv) :
    (Inventory.run s cs).Inv := by
  sorry

/-- 演習13-2: 操作列を2つに分けて実行しても結果は同じ -/
theorem run_append (s : Inventory) (cs ds : List Cmd) :
    Inventory.run s (cs ++ ds) = Inventory.run (Inventory.run s cs) ds := by
  sorry

/-- 空き在庫 (引当されていない在庫) -/
def Inventory.available (s : Inventory) : Nat := s.onHand - s.reserved

/-- 演習13-3: 出荷しても空き在庫は変わらない (引当済みの分を出すだけなので)
(ヒント: 第12章の ship_inv と同じく `show` と `split`) -/
theorem ship_available (s : Inventory) (n : Nat) (h : s.Inv) :
    Inventory.available (s.apply (.ship n)) = Inventory.available s := by
  sorry

end Ch13
