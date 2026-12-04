/-! # 第2章 解答例 -/

namespace Solution.Ch02

inductive Weekday where
  | sunday | monday | tuesday | wednesday | thursday | friday | saturday
  deriving Repr

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  deriving Repr

def Weekday.next : Weekday → Weekday
  | .sunday    => .monday
  | .monday    => .tuesday
  | .tuesday   => .wednesday
  | .wednesday => .thursday
  | .thursday  => .friday
  | .friday    => .saturday
  | .saturday  => .sunday

example : Weekday.saturday.next = Weekday.sunday := rfl
example : Weekday.monday.next = Weekday.tuesday := rfl

def orDefault (o : Option Nat) (d : Nat) : Nat :=
  match o with
  | some n => n
  | none => d

example : orDefault (some 3) 0 = 3 := rfl
example : orDefault none 7 = 7 := rfl

def Shape.area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h

example : (Shape.circle 2).area = 12 := rfl
example : (Shape.rect 3 4).area = 12 := rfl

inductive Signal where
  | red | yellow | green
  deriving Repr

def Signal.canGo : Signal → Bool
  | .green => true
  | _ => false

example : Signal.green.canGo = true := rfl
example : Signal.red.canGo = false := rfl

end Solution.Ch02
