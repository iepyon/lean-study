/-!
# 第1章 値・関数・型

Lean ではすべての値に型がある。この章では、値・型・関数の書き方を覚える。

## このリポジトリのファイルの読み方

- `-- ...` は1行コメント。Lean は読み飛ばす
- `/-! ... -/` や `/-- ... -/` は複数行のコメント（説明文）。この文章もその中に書いてある
- `#eval 式` : 式を計算して結果を表示する
- `#check 式` : 式の型を表示する
- `namespace Ch01` から `end Ch01` までは「名前の箱」。
  章ごとに箱を分けて、別の章で同じ名前の関数を作ってもぶつからないようにしている
- `sorry` は「ここはあとで書く」という仮置き。演習では、これを自分のコードに置き換える

カーソルを各行に置いて、右側の Infoview で結果を確認しよう。
行末の `-- 3` のようなコメントは、表示されるはずの結果。
-/

namespace Ch01

/-! ## 値と型 -/

#eval 1 + 2                  -- 3
#eval "Hello, " ++ "Lean"    -- "Hello, Lean"
#eval 10 / 3                 -- 3 (Nat の割り算は切り捨て)
#eval (10 : Int) - 20        -- -10
-- `(10 : Int)` は「この 10 は Int（整数）として扱う」という型の指定。
-- 何も書かないと自然数 Nat になり、Nat はマイナスにならない（0 で止まる）
#eval 10 - 20                -- 0 (Nat なので 0 で止まる)

#check (3 : Nat)             -- Nat (自然数: 0, 1, 2, ...)
#check (-3 : Int)            -- Int (整数)
#check "abc"                 -- String
#check true                  -- Bool

/-! ## 関数定義

`def 名前 (引数 : 型) : 戻り値の型 := 本体` の形で書く。
関数を呼ぶときは括弧もカンマも使わず、`double 21` や `add 1 2` のように空白で並べる。 -/

def double (n : Nat) : Nat := n * 2

#eval double 21              -- 42

def add (x y : Nat) : Nat := x + y

#eval add 1 2                -- 3
#check add                   -- Nat → Nat → Nat （Nat を2つ受け取って Nat を返す）
#check add 1                 -- Nat → Nat （引数を1つだけ渡すと「残り1つを待つ関数」になる。部分適用）

/-! ## 無名関数と高階関数

`fun x => 式` は名前のない関数（無名関数、ラムダ式）。
`map` のように「関数を引数に取る関数」を高階関数と呼ぶ。 -/

#eval (fun x => x * x) 5             -- 25
#eval [1, 2, 3].map (fun x => x * 10) -- [10, 20, 30]
#eval [1, 2, 3].map (· * 10)          -- `·` は無名関数の省略記法

/-! ## 条件分岐とローカル変数

- `if 条件 then A else B` : 条件分岐。Lean では else を省略できない（必ず値を返すため）
- `let 名前 := 式` : その下だけで使える変数（ローカル変数）。一度決めたら変更できない
- 名前の `'`（プライム）は、名前の一部として使える記号。`abs` は既にあるので `abs'` にした -/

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

/-- 演習1-1: 3倍する関数 (ヒント: `double` をまねる) -/
def triple (n : Nat) : Nat := sorry

-- example : triple 4 = 12 := rfl

/-- 演習1-2: 2つの文字列を半角スペースでつなぐ ("Hello" "Lean" ↦ "Hello Lean")
(ヒント: 文字列の連結は `++`) -/
def joinWithSpace (a b : String) : String := sorry

-- #eval joinWithSpace "Hello" "Lean"

/-- 演習1-3: 関数 `f` を `x` に2回適用する
(ヒント: 1回適用は `f x`。その結果にもう一度 f を適用する。括弧が必要) -/
def twice (f : Nat → Nat) (x : Nat) : Nat := sorry

-- example : twice (· + 3) 10 = 16 := rfl

/-- 演習1-4: 大きいほうを返す (if を使ってみよう) -/
def myMax (a b : Nat) : Nat := sorry

-- example : myMax 3 8 = 8 := rfl
-- example : myMax 9 2 = 9 := rfl

end Ch01
