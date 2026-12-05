/-!
# 第5章 1 + 1 = 2 を証明する

数学の証明が初めてでも大丈夫。この章では **自然数を自分で作り**、
「1 + 1 = 2」がなぜ正しいのかを、定義までさかのぼって確かめる。

「当たり前でしょ」と思うかもしれない。でも Lean は当たり前を受け付けない。
すべては **定義** から出発し、定義に従って計算・推論できることだけが正しいと認められる。
これが、この先のすべての証明の土台になる。

## 自然数をゼロから作る

自然数（0, 1, 2, 3, ...）は、たった2つのルールで作れる（ペアノの公理の考え方）。

1. `zero`（0）は自然数
2. `n` が自然数なら、その「次の数」`succ n` も自然数（succ は successor = 後者）

つまり 1 は「0 の次」、2 は「0 の次の次」。第2章の帰納型そのもの。
-/

namespace Ch05

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr

open MyNat

def one   : MyNat := succ zero
def two   : MyNat := succ (succ zero)
def three : MyNat := succ (succ (succ zero))

#eval two     -- Ch05.MyNat.succ (Ch05.MyNat.succ (Ch05.MyNat.zero))

/-!
## 足し算を定義する

足し算も2つのルールで決める。右側の数について場合分けする。

1. `n + 0 = n`              （0 を足しても変わらない）
2. `n + succ m = succ (n + m)` （「次の数」を足すのは、足してから「次」にするのと同じ）

たとえば `n + 2` は `succ (n + 1)` になり、さらに `succ (succ (n + 0))`、最後に `succ (succ n)`。
「1 を足す」を繰り返しているだけ。
-/

def MyNat.add : MyNat → MyNat → MyNat
  | n, zero => n                       -- ルール1
  | n, succ m => succ (MyNat.add n m)  -- ルール2

-- 第4章の型クラスで、`+` 記号を使えるようにする
instance : Add MyNat where
  add := MyNat.add

#eval one + one    -- succ (succ zero)、つまり 2

/-!
## 1 + 1 = 2

いよいよ証明。`rfl`（reflexivity = 反射律）は
「両辺を定義どおりに計算したら同じになる」ことを Lean に確かめさせる。
-/

theorem one_add_one : one + one = two := rfl

/-!
`rfl` の一言で終わってしまうので、中で何が起きているかを `show` で1歩ずつ見てみよう。
`show` は「ゴールを、計算上同じ別の形に書き直す」タクティク。
書き直した形が本当に同じでなければ、Lean はエラーにする。
-/

theorem one_add_one_step : one + one = two := by
  -- one と two を中身に置き換える
  show succ zero + succ zero = succ (succ zero)
  -- ルール2: n + succ m = succ (n + m)。ここでは n = succ zero, m = zero
  show succ (succ zero + zero) = succ (succ zero)
  -- ルール1: n + zero = n
  show succ (succ zero) = succ (succ zero)
  -- 両辺がまったく同じになった
  rfl

/-! Lean に最初から入っている自然数 `Nat` も、まったく同じ作り方をしている。 -/

#check Nat.zero    -- Nat
#check Nat.succ    -- Nat → Nat
example : 1 + 1 = 2 := rfl

/-!
## rfl では証明できない「当たり前」

ルール1から `n + zero = n` はすぐわかる。では `zero + n = n` は？
ルールは右側の数で場合分けしているので、左に zero があっても計算が進まない。
`n` が何かわからない限り、どちらのルールも使えない。

このような「すべての n について」の証明には **帰納法** を使う。ドミノ倒しと同じ考え方。

- 最初のドミノが倒れる: `n = zero` のとき成り立つ
- 1つ倒れたら次も倒れる: `m` で成り立つなら `succ m` でも成り立つ

この2つが言えれば、すべての自然数で成り立つ。
詳しくは第8章で学ぶので、ここでは雰囲気をつかめれば十分。
-/

theorem add_zero (n : MyNat) : n + zero = n := rfl

theorem zero_add (n : MyNat) : zero + n = n := by
  induction n with
  | zero =>
    -- 最初のドミノ: zero + zero = zero。ルール1で計算できる
    rfl
  | succ m ih =>
    -- ih (帰納法の仮定) : zero + m = m   ← 1つ前のドミノは倒れている
    -- ゴール: zero + succ m = succ m
    show succ (zero + m) = succ m    -- ルール2で1歩計算
    rw [ih]                          -- ih を使って zero + m を m に書き換える

/-!
## 演習
-/

def four : MyNat := succ (succ (succ (succ zero)))

/-- 演習5-1: 2 + 2 = 4 -/
theorem two_add_two : two + two = four := by
  sorry

/-- 演習5-2: 1 + 2 = 3 を、`show` で1歩ずつ計算して証明する
(ルール2を2回、ルール1を1回使う) -/
theorem one_add_two_step : one + two = three := by
  show succ zero + succ (succ zero) = succ (succ (succ zero))
  sorry

/-- 掛け算の定義: n * 0 = 0、n * succ m = n * m + n -/
def MyNat.mul : MyNat → MyNat → MyNat
  | _, zero => zero
  | n, succ m => MyNat.mul n m + n

instance : Mul MyNat where
  mul := MyNat.mul

/-- 演習5-3: 2 * 2 = 4 -/
theorem two_mul_two : two * two = four := by
  sorry

/-- 演習5-4: 左側の succ は外に出せる (帰納法。zero_add の証明をまねる)
(ヒント: succ の場合は `show succ (succ n + k) = succ (succ (n + k))` としてから `rw [ih]`) -/
theorem succ_add (n m : MyNat) : succ n + m = succ (n + m) := by
  sorry

/-- 演習5-5 (発展): 足し算の交換法則。zero_add と succ_add を使う
(ヒント: m について帰納法。
zero の場合は `show n = zero + n` としてから `rw [zero_add]`。
succ の場合は `show succ (n + k) = succ k + n` としてから `rw [succ_add, ih]`) -/
theorem add_comm (n m : MyNat) : n + m = m + n := by
  sorry

/-!
## まとめ

- Lean では、自然数も足し算も **定義** から始まる
- `rfl` は「定義どおりに計算したら両辺が同じ」を確かめる
- 計算だけでは済まない「すべての n について」は帰納法で証明する
- 交換法則のような「当たり前」も、定義から積み上げて証明できる

この積み上げ方は、Natural Number Game（ブラウザで遊べる証明ゲーム）でさらに練習できる。
-/

end Ch05
