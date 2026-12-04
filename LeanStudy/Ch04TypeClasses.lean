/-!
# 第4章 型クラス

型クラスは「この型はこの操作ができる」という約束。
`instance` で、ある型がその約束を満たすことを宣言する。
`+` や `toString` も型クラス (`Add`, `ToString`) で実現されている。
-/

namespace Ch04

/-! ## 既存の型クラスに instance を与える -/

structure Money where
  yen : Nat
  deriving Repr

instance : Add Money where
  add a b := ⟨a.yen + b.yen⟩

instance : ToString Money where
  toString m := s!"{m.yen}円"

#eval toString (Money.mk 100 + Money.mk 250)   -- "350円"

/-! ## 自作の型クラス -/

class HasArea (α : Type) where
  area : α → Nat

structure Square where
  side : Nat

instance : HasArea Square where
  area s := s.side * s.side

-- `[HasArea α]` は「α が HasArea のインスタンスであること」を要求する
def totalArea {α : Type} [HasArea α] (xs : List α) : Nat :=
  (xs.map HasArea.area).foldl (· + ·) 0

#eval totalArea [Square.mk 2, Square.mk 3]     -- 13

/-! ## 演習 -/

structure Vec2 where
  x : Int
  y : Int
  deriving Repr

/-- 演習4-1: Vec2 を "(1, 2)" の形で表示できるようにする -/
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

/-- 演習4-4: HasArea を持つ任意の型のリストから、最大の面積を返す (空なら 0) -/
def maxArea {α : Type} [HasArea α] (xs : List α) : Nat := sorry

-- #eval maxArea [Square.mk 2, Square.mk 5, Square.mk 3]   -- 25

end Ch04
