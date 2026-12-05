/-!
# 第3章 構造体と再帰

- `structure` で複数の値をまとめた型を作る（他の言語のクラスやレコードに近い。ただし値は変更できない）
- リストを **再帰**（関数の中で自分自身を呼ぶ）で処理する

Lean には for 文での書き換えがないので（do 記法を除く）、繰り返しは基本的に再帰で書く。
再帰で書いた関数は、第8章の帰納法でそのまま性質を証明できる。
-/

namespace Ch03

/-! ## 構造体 -/

structure Point where
  x : Int
  y : Int
  deriving Repr

-- 作り方1: フィールド名を書く
def origin : Point := { x := 0, y := 0 }

-- 作り方2: `Point.mk 1 2`（structure を作ると自動で mk という作り方が用意される）
-- 作り方3: `⟨1, 2⟩`（無名コンストラクタ記法。型がわかっている場所で使える。⟨ は \< で入力）
-- フィールドは `p.x` のように取り出す
def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

#eval (Point.mk 1 2).add ⟨3, 4⟩   -- { x := 4, y := 6 }

-- 一部のフィールドだけ変えたコピーを作る（元の origin は変わらない）
#eval { origin with y := 5 }       -- { x := 0, y := 5 }

/-! ## リストと再帰

リストは次の2つの形のどちらか（第2章の帰納型と同じ仕組み）。

- `[]` : 空のリスト
- `x :: xs` : 先頭の要素 `x` と、残りのリスト `xs`（`[1, 2, 3]` は `1 :: [2, 3]`）

この2つの場合を書けば、どんな長さのリストも処理できる。 -/

/-- 合計 = 先頭 + 残りの合計。残りの合計は sumList 自身に任せる -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs
-- sumList [1, 2, 3] = 1 + sumList [2, 3] = 1 + (2 + sumList [3]) = 1 + (2 + (3 + 0)) = 6

#eval sumList [1, 2, 3, 4]         -- 10

/-- 自然数でも同じ考え方。`n + 1` というパターンは「1以上の数」に合い、n にはその1つ前の数が入る -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

#eval fact 5                       -- 120

/-- どんな型のリストにも使える関数（多相関数）。
`{α β : Type}` は「α と β は何かの型」という意味。`{ }` で囲むと、
呼び出すときに型を書かなくても Lean が推測してくれる（暗黙の引数） -/
def myMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs

#eval myMap (· + 1) [1, 2, 3]      -- [2, 3, 4]

/-! ## 演習 -/

/-- 演習3-1: 点の座標を k 倍する (ヒント: Point.add をまねる) -/
def Point.scale (k : Int) (p : Point) : Point := sorry

-- #eval Point.scale 2 ⟨1, -3⟩    -- { x := 2, y := -6 }

/-- 演習3-2: リストの長さ (List.length を使わずに)
(ヒント: 空なら 0、`_ :: xs` なら「残りの長さ + 1」) -/
def myLength {α : Type} : List α → Nat := sorry

-- example : myLength [5, 6, 7] = 3 := rfl

/-- 演習3-3: リストを逆順にする (`++` を使ってよい)
(ヒント: `x :: xs` の逆順は「xs の逆順」の後ろに `[x]` をつなげたもの) -/
def myReverse {α : Type} : List α → List α := sorry

-- example : myReverse [1, 2, 3] = [3, 2, 1] := rfl

/-- 演習3-4: フィボナッチ数 (fib 0 = 0, fib 1 = 1, fib (n+2) = fib n + fib (n+1))
(ヒント: パターンを `| 0 => ...` `| 1 => ...` `| n + 2 => ...` の3つに分ける) -/
def fib : Nat → Nat := sorry

-- example : fib 10 = 55 := rfl

/-- 演習3-5: 条件を満たす要素だけ残す (List.filter を使わずに)
(ヒント: `x :: xs` の場合、`if p x then ... else ...` で x を残すか決める) -/
def myFilter {α : Type} (p : α → Bool) : List α → List α := sorry

-- example : myFilter (· % 2 == 0) [1, 2, 3, 4] = [2, 4] := rfl

end Ch03
