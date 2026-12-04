/-!
# 第2章 帰納型とパターンマッチ

`inductive` で「いくつかの形のうちどれか」を表す型を作れる。
値を使う側は `match`（パターンマッチ）で形ごとに場合分けする。
-/

namespace Ch02

/-! ## 列挙型 -/

inductive Weekday where
  | sunday | monday | tuesday | wednesday | thursday | friday | saturday
  deriving Repr

open Weekday

def isWeekend : Weekday → Bool
  | saturday | sunday => true
  | _ => false

#eval isWeekend saturday     -- true
#eval isWeekend monday       -- false

/-! ## データを持つ帰納型

コンストラクタごとに違うデータを持たせられる。 -/

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  deriving Repr

#eval Shape.circle 3
#eval Shape.rect 2 5

def Shape.name : Shape → String
  | .circle _ => "円"
  | .rect _ _ => "長方形"

#eval (Shape.rect 2 5).name  -- "長方形"

/-! ## Option : 値が「ないかもしれない」 -/

def safeDiv (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b)

#eval safeDiv 10 2           -- some 5
#eval safeDiv 10 0           -- none

def describe (o : Option Nat) : String :=
  match o with
  | none => "値なし"
  | some n => s!"値は {n}"

#eval describe (safeDiv 10 2)

/-! ## 演習 -/

/-- 演習2-1: 翌日を返す (saturday の翌日は sunday) -/
def Weekday.next : Weekday → Weekday := sorry

-- example : Weekday.saturday.next = Weekday.sunday := rfl
-- example : Weekday.monday.next = Weekday.tuesday := rfl

/-- 演習2-2: `some n` なら `n`、`none` なら既定値 `d` を返す -/
def orDefault (o : Option Nat) (d : Nat) : Nat := sorry

-- example : orDefault (some 3) 0 = 3 := rfl
-- example : orDefault none 7 = 7 := rfl

/-- 演習2-3: 面積を求める。円は円周率を 3 として `3 * r * r` で近似する -/
def Shape.area : Shape → Nat := sorry

-- example : (Shape.circle 2).area = 12 := rfl
-- example : (Shape.rect 3 4).area = 12 := rfl

/-! 演習2-4: 信号の色を表す帰納型 `Signal`（red / yellow / green）を自分で定義し、
「進んでよいか」を返す `Signal.canGo` を作ってみよう（green のときだけ true）。
ここは自由記述。下に書いてみよう。 -/

end Ch02
