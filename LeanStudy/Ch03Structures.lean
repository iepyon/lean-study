/-!
# 第3章 構造体と再帰

- `structure` で複数の値をまとめた型を作る
- リストは `[]`（空）か `x :: xs`（先頭と残り）のどちらか。
  この形でパターンマッチして再帰的に処理する
-/

namespace Ch03

/-! ## 構造体 -/

structure Point where
  x : Int
  y : Int
  deriving Repr

def origin : Point := { x := 0, y := 0 }

-- 無名コンストラクタ記法 ⟨_, _⟩ でも作れる (⟨ は \< で入力)
def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

#eval (Point.mk 1 2).add ⟨3, 4⟩   -- { x := 4, y := 6 }

-- 一部のフィールドだけ変えたコピー
#eval { origin with y := 5 }       -- { x := 0, y := 5 }

/-! ## リストと再帰 -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

#eval sumList [1, 2, 3, 4]         -- 10

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

#eval fact 5                       -- 120

-- 型引数 α を取る多相関数
def myMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs

#eval myMap (· + 1) [1, 2, 3]      -- [2, 3, 4]

/-! ## 演習 -/

/-- 演習3-1: 点の座標を k 倍する -/
def Point.scale (k : Int) (p : Point) : Point := sorry

-- #eval Point.scale 2 ⟨1, -3⟩    -- { x := 2, y := -6 }

/-- 演習3-2: リストの長さ (List.length を使わずに) -/
def myLength {α : Type} : List α → Nat := sorry

-- example : myLength [5, 6, 7] = 3 := rfl

/-- 演習3-3: リストを逆順にする (`++` を使ってよい) -/
def myReverse {α : Type} : List α → List α := sorry

-- example : myReverse [1, 2, 3] = [3, 2, 1] := rfl

/-- 演習3-4: フィボナッチ数 (fib 0 = 0, fib 1 = 1, fib (n+2) = fib n + fib (n+1)) -/
def fib : Nat → Nat := sorry

-- example : fib 10 = 55 := rfl

/-- 演習3-5: 条件を満たす要素だけ残す (List.filter を使わずに) -/
def myFilter {α : Type} (p : α → Bool) : List α → List α := sorry

-- example : myFilter (· % 2 == 0) [1, 2, 3, 4] = [2, 4] := rfl

end Ch03
