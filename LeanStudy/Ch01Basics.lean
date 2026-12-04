/-!
# 第1章 値・関数・型

Lean ではすべての値に型がある。
- `#eval 式` : 式を評価して結果を表示する
- `#check 式` : 式の型を表示する

カーソルを各行に置いて、右側の Infoview で結果を確認しよう。
-/

namespace Ch01

/-! ## 値と型 -/

#eval 1 + 2                  -- 3
#eval "Hello, " ++ "Lean"    -- "Hello, Lean"
#eval 10 / 3                 -- 3 (Nat の割り算は切り捨て)
#eval (10 : Int) - 20        -- -10

#check (3 : Nat)             -- Nat (自然数: 0, 1, 2, ...)
#check (-3 : Int)            -- Int (整数)
#check "abc"                 -- String
#check true                  -- Bool

/-! ## 関数定義

`def 名前 (引数 : 型) : 戻り値の型 := 本体` の形で書く。 -/

def double (n : Nat) : Nat := n * 2

#eval double 21              -- 42

def add (x y : Nat) : Nat := x + y

#check add                   -- Nat → Nat → Nat
#check add 1                 -- Nat → Nat (部分適用)

/-! ## 無名関数と高階関数 -/

#eval (fun x => x * x) 5             -- 25
#eval [1, 2, 3].map (fun x => x * 10) -- [10, 20, 30]
#eval [1, 2, 3].map (· * 10)          -- `·` は無名関数の省略記法

/-! ## 条件分岐とローカル変数 -/

def abs' (x : Int) : Int :=
  if x < 0 then -x else x

def hypot2 (a b : Nat) : Nat :=
  let a2 := a * a
  let b2 := b * b
  a2 + b2

#eval abs' (-7)              -- 7
#eval hypot2 3 4             -- 25

/-!
## 演習

`sorry` を消して実装しよう。解けたら下の `example` のコメントを外し、
エラーが出なければ正解。
-/

/-- 演習1-1: 3倍する関数 -/
def triple (n : Nat) : Nat := sorry

-- example : triple 4 = 12 := rfl

/-- 演習1-2: 2つの文字列を半角スペースでつなぐ ("Hello" "Lean" ↦ "Hello Lean") -/
def joinWithSpace (a b : String) : String := sorry

-- #eval joinWithSpace "Hello" "Lean"

/-- 演習1-3: 関数 `f` を `x` に2回適用する -/
def twice (f : Nat → Nat) (x : Nat) : Nat := sorry

-- example : twice (· + 3) 10 = 16 := rfl

/-- 演習1-4: 大きいほうを返す (if を使ってみよう) -/
def myMax (a b : Nat) : Nat := sorry

-- example : myMax 3 8 = 8 := rfl
-- example : myMax 9 2 = 9 := rfl

end Ch01
