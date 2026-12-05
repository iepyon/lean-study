/-!
# 第2章 帰納型とパターンマッチ

`inductive` で「いくつかの形のうちどれか」を表す型を作れる。
TypeScript の union 型や、C# / Java の enum に近い。
値を使う側は `match`（パターンマッチ）で形ごとに場合分けする。

この型は、後の章で自然数（第5章）やコマンド（第12章）を作るのにも使う、とても大事な道具。
-/

namespace Ch02

/-! ## 列挙型

`|` の後ろに並べたものを **コンストラクタ**（値の作り方）と呼ぶ。
`deriving Repr` は「#eval で表示できるようにする」という指定のおまじない。 -/

inductive Weekday where
  | sunday | monday | tuesday | wednesday | thursday | friday | saturday
  deriving Repr

-- 本当の名前は `Weekday.saturday`。`open Weekday` すると `saturday` だけで書ける
open Weekday

/-- 関数の引数で直接パターンマッチする書き方。
`| パターン => 結果` を上から順に試し、最初に合ったものを使う -/
def isWeekend : Weekday → Bool
  | saturday | sunday => true    -- `|` で区切ると「どれかに合えば」
  | _ => false                   -- `_` は「それ以外なんでも」

#eval isWeekend saturday     -- true
#eval isWeekend monday       -- false

/-! ## データを持つ帰納型

コンストラクタごとに違うデータを持たせられる。
円なら半径、長方形なら幅と高さ、のように。 -/

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  deriving Repr

#eval Shape.circle 3
#eval Shape.rect 2 5

/-- 名前を `Shape.name` にすると、`s.name` の形でも呼べる（ドット記法）。
パターンの `.circle` は `Shape.circle` の省略形（型が Shape だとわかっているので省ける）。
`_` は「中のデータは使わない」という意味 -/
def Shape.name : Shape → String
  | .circle _ => "円"
  | .rect _ _ => "長方形"

#eval (Shape.rect 2 5).name  -- "長方形"

/-! ## Option : 値が「ないかもしれない」

`Option Nat` は「Nat の値がある（`some 値`）か、ない（`none`）か」を表す型。
null の代わりに使う。null と違い、使う側が `none` の場合を書き忘れるとエラーになる。 -/

def safeDiv (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b)

#eval safeDiv 10 2           -- some 5
#eval safeDiv 10 0           -- none

/-- 引数を受け取ってから `match 変数 with` で場合分けする書き方。
上の isWeekend の書き方と同じ意味で、どちらを使ってもよい。
`s!"...{n}..."` は文字列の中に値を埋め込む書き方（テンプレート文字列） -/
def describe (o : Option Nat) : String :=
  match o with
  | none => "値なし"
  | some n => s!"値は {n}"

#eval describe (safeDiv 10 2)

/-! ## 演習 -/

/-- 演習2-1: 翌日を返す (saturday の翌日は sunday)
(ヒント: 7つの曜日すべてについて `| .sunday => .monday` のように書く) -/
def Weekday.next : Weekday → Weekday := sorry

-- example : Weekday.saturday.next = Weekday.sunday := rfl
-- example : Weekday.monday.next = Weekday.tuesday := rfl

/-- 演習2-2: `some n` なら `n`、`none` なら既定値 `d` を返す
(ヒント: describe と同じく `match o with`) -/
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
