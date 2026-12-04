/-! # 第4章 解答例 -/

namespace Solution.Ch04

class HasArea (α : Type) where
  area : α → Nat

structure Square where
  side : Nat

instance : HasArea Square where
  area s := s.side * s.side

def totalArea {α : Type} [HasArea α] (xs : List α) : Nat :=
  (xs.map HasArea.area).foldl (· + ·) 0

structure Vec2 where
  x : Int
  y : Int
  deriving Repr

instance : ToString Vec2 where
  toString v := s!"({v.x}, {v.y})"

#eval toString (Vec2.mk 1 2)   -- "(1, 2)"

instance : Add Vec2 where
  add a b := ⟨a.x + b.x, a.y + b.y⟩

#eval Vec2.mk 1 2 + Vec2.mk 3 4   -- { x := 4, y := 6 }

structure Rect where
  w : Nat
  h : Nat

instance : HasArea Rect where
  area r := r.w * r.h

#eval totalArea [Rect.mk 2 3, Rect.mk 1 1]   -- 7

def maxArea {α : Type} [HasArea α] (xs : List α) : Nat :=
  (xs.map HasArea.area).foldl max 0

#eval maxArea [Square.mk 2, Square.mk 5, Square.mk 3]   -- 25

end Solution.Ch04
