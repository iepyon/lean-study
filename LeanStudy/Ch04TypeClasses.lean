/-!
# 第4章 型クラス

型クラスは「この型はこの操作ができる」という約束。他の言語のインターフェースに近い。

- `class` : 約束を定義する（どんな操作が必要か）
- `instance` : ある型がその約束を満たすことを宣言し、操作の中身を書く

`+` や `toString` も型クラス（`Add`, `ToString`）で実現されている。
だから自分の型に `Add` の instance を書けば、その型でも `+` が使えるようになる。
第5章では、この仕組みで自作の自然数に `+` を使えるようにする。
-/

namespace Ch04

/-! ## 既存の型クラスに instance を与える -/

structure Money where
  yen : Nat
  deriving Repr

-- 「Money は足し算ができる」と宣言し、足し算の中身を書く
instance : Add Money where
  add a b := ⟨a.yen + b.yen⟩   -- 金額同士を足した Money を作る

instance : ToString Money where
  toString m := s!"{m.yen}円"

#eval toString (Money.mk 100 + Money.mk 250)   -- "350円"

/-! ## 自作の型クラス

「面積を計算できる」という約束を自分で作ってみる。 -/

class HasArea (α : Type) where
  area : α → Nat

structure Square where
  side : Nat

instance : HasArea Square where
  area s := s.side * s.side

/-- 面積の合計。正方形でも長方形でも、HasArea の約束を満たす型なら何でも使える。
- `[HasArea α]` は「α は HasArea の約束を満たしていること」という条件
- `xs.map HasArea.area` で、各要素の面積のリストを作る
- `.foldl (· + ·) 0` は、0 から始めて左から順に足していく（リストの合計） -/
def totalArea {α : Type} [HasArea α] (xs : List α) : Nat :=
  (xs.map HasArea.area).foldl (· + ·) 0

#eval totalArea [Square.mk 2, Square.mk 3]     -- 13

/-! ## 演習 -/

structure Vec2 where
  x : Int
  y : Int
  deriving Repr

/-- 演習4-1: Vec2 を "(1, 2)" の形で表示できるようにする (ヒント: Money の ToString をまねて `s!"..."`) -/
instance : ToString Vec2 where
  toString v := sorry

-- #eval toString (Vec2.mk 1 2)   -- "(1, 2)"

/-- 演習4-2: Vec2 同士の足し算 `+` を使えるようにする -/
instance : Add Vec2 where
  add a b := sorry

-- #eval Vec2.mk 1 2 + Vec2.mk 3 4   -- { x := 4, y := 6 }

structure Rect where
  w : Nat
  h : Nat

/-- 演習4-3: Rect を HasArea のインスタンスにする -/
instance : HasArea Rect where
  area r := sorry

-- #eval totalArea [Rect.mk 2 3, Rect.mk 1 1]   -- 7

/-- 演習4-4: HasArea を持つ任意の型のリストから、最大の面積を返す (空なら 0)
(ヒント: totalArea の `(· + ·)` を `max` に変えるだけ) -/
def maxArea {α : Type} [HasArea α] (xs : List α) : Nat := sorry

-- #eval maxArea [Square.mk 2, Square.mk 5, Square.mk 3]   -- 25

end Ch04
