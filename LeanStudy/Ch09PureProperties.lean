/-!
# 第9章 純粋関数の性質を証明する

副作用のない関数（純粋関数）は、同じ入力に必ず同じ出力を返す。
そのため「入力と出力の関係」を定理として書きやすく、証明と最も相性がよい。
料金計算・変換・正規化・検証のような業務の中核ロジックは、純粋関数として書けることが多い。

プロパティベーステスト（PBT）でよく使う「性質のパターン」は、そのまま定理の型になる。
PBT はランダムな入力で確かめ、Lean は全入力について証明する。

| パターン | 定理の形 | この章の例 |
|---|---|---|
| 往復 | `decode (encode x) = some x` | 会員ランク ↔ コード |
| 冪等 | `f (f x) = f x` | 割引率の上限、電話番号の正規化 |
| 不変量 | 変換しても変わらない量がある | 税込にしても数量の合計は同じ |
| 単調性 | `a ≤ b → f a ≤ f b` | 購入額が増えればポイントは減らない |
| 範囲 | 出力がいつも決まった範囲に入る | 割引後の価格は元の価格以下 |
| 別ルート | 順番を変えても同じ結果になる（ならない） | クーポンの適用順、税の端数処理 |

この章で使うのは、主に第6〜8章のタクティク（`cases` `rfl` `simp` `omega` `induction` `decide`）。

## この章で新しく使う書き方

| 書き方 | 意味 |
|---|---|
| `unfold f` | ゴールの中の関数 `f` を、定義の中身に置き換える（展開する） |
| `have 名前 : 命題 := 証明` | 途中で使う事実を、仮定として手元に置く。omega などがそれを使えるようになる |
| `t1 <;> t2` | t1 で分かれた **すべての** ゴールに t2 を使う |
| `Nat.mul_le_mul_left` など | Lean に最初から入っている証明済みの公式（補題）。`#check Nat.mul_le_mul_left` で中身を確認できる |
-/

namespace Ch09

/-! ## 1. 往復：変換して戻すと元に戻る

API や DB との変換で「書いたものが読めない」バグを防ぐ。 -/

inductive Rank where
  | bronze | silver | gold
  deriving Repr, DecidableEq

def Rank.toCode : Rank → String
  | .bronze => "B"
  | .silver => "S"
  | .gold => "G"

def Rank.fromCode : String → Option Rank
  | "B" => some .bronze
  | "S" => some .silver
  | "G" => some .gold
  | _ => none

/-- すべてのランクについて、コードにしてから戻すと元のランクになる -/
theorem Rank.fromCode_toCode (r : Rank) : Rank.fromCode r.toCode = some r := by
  cases r <;> rfl     -- `<;>` は「分かれたすべてのゴールに rfl を使う」

/-! ## 2. 冪等：2回やっても1回と同じ

正規化や上限処理は「何度かけても結果が変わらない」べき。
画面とサーバーの両方で同じ処理をかけても安全だとわかる。 -/

/-- 割引率を最大 50% に抑える -/
def capRate (r : Nat) : Nat := min r 50

theorem capRate_idem (r : Nat) : capRate (capRate r) = capRate r := by
  -- 【前】 ⊢ capRate (capRate r) = capRate r
  unfold capRate
  -- 【後】 ⊢ min (min r 50) 50 = min r 50   （capRate を中身に置き換えた）
  omega               -- omega は min や max も扱える

/-! ## 3. 不変量：変換しても変わらないもの -/

structure Line where
  price : Nat
  qty : Nat
  deriving Repr

/-- 税込価格にする (10%、切り捨て) -/
def addTax (l : Line) : Line := { l with price := l.price * 110 / 100 }

/-- 税込にしても明細の行数は変わらない -/
theorem addTax_length (ls : List Line) : (ls.map addTax).length = ls.length := by
  simp

/-! ## 4. 単調性：入力が増えれば出力は減らない -/

/-- 100円ごとに1ポイント -/
def points (amount : Nat) : Nat := amount / 100

theorem points_mono (a b : Nat) (h : a ≤ b) : points a ≤ points b := by
  unfold points
  omega               -- 定数での割り算も omega が扱える

/-! ## 5. 範囲：出力がいつも範囲に収まる -/

/-- 割引後の価格 (割引率は capRate で 50% までに抑える) -/
def discounted (p r : Nat) : Nat := p * (100 - capRate r) / 100

/-- 割引しても元の価格を超えない。掛け算が入るので、補題を組み合わせる -/
theorem discounted_le (p r : Nat) : discounted p r ≤ p := by
  unfold discounted
  -- 【後】 ⊢ p * (100 - capRate r) / 100 ≤ p
  apply Nat.div_le_of_le_mul          -- 公式「a ≤ c * b なら a / c ≤ b」を後ろから使う
  -- 【後】 ⊢ p * (100 - capRate r) ≤ 100 * p   （割り算が消えた）
  -- omega は p * (100 - capRate r) のような「変数 × 変数」は計算できない。
  -- そこで「p * (100 - capRate r) ≤ p * 100」という事実を公式から作って手元に置く
  have : p * (100 - capRate r) ≤ p * 100 := Nat.mul_le_mul_left p (Nat.sub_le 100 _)
  omega

/-! ## 6. 別ルート：順番を変えても同じか

「同じになるはず」と思い込みやすいところに業務バグが潜む。
成り立たないときは `decide` で具体的な反例を示せる。 -/

def amountOff (c p : Nat) : Nat := p - c                  -- 定額引き
def percentOff (r p : Nat) : Nat := p * (100 - r) / 100   -- 率引き

/-- 定額クーポン同士は、どちらを先に使っても同じ -/
theorem amountOff_comm (a b p : Nat) :
    amountOff a (amountOff b p) = amountOff b (amountOff a p) := by
  unfold amountOff
  omega

/-- 率引きと定額引きは、順番で結果が変わる (1000円、10%引き、100円引き: 810円 と 800円) -/
example : percentOff 10 (amountOff 100 1000) ≠ amountOff 100 (percentOff 10 1000) := by
  decide

/-- 消費税 10% (切り捨て) -/
def tax (p : Nat) : Nat := p * 10 / 100

/-- 明細ごとに税を計算して足すのと、合計してから税を計算するのとでは結果が違う -/
example : tax 15 + tax 15 ≠ tax (15 + 15) := by decide     -- 1 + 1 と 3

/-!
## 演習
-/

inductive PayMethod where
  | card | bank | cash
  deriving Repr, DecidableEq

def PayMethod.toCode : PayMethod → String
  | .card => "CARD"
  | .bank => "BANK"
  | .cash => "CASH"

def PayMethod.fromCode : String → Option PayMethod
  | "CARD" => some .card
  | "BANK" => some .bank
  | "CASH" => some .cash
  | _ => none

/-- 演習9-1 (往復): 支払方法のコード変換 -/
theorem PayMethod.fromCode_toCode (m : PayMethod) :
    PayMethod.fromCode m.toCode = some m := by
  sorry

/-- 電話番号などから数字以外を取り除く -/
def digitsOnly (s : List Char) : List Char := s.filter Char.isDigit

/-- 演習9-2 (冪等): 正規化を2回かけても1回と同じ
(ヒント: `simp [digitsOnly, List.filter_filter]`) -/
theorem digitsOnly_idem (s : List Char) : digitsOnly (digitsOnly s) = digitsOnly s := by
  sorry

def totalQty : List Line → Nat
  | [] => 0
  | l :: ls => l.qty + totalQty ls

/-- 演習9-3 (不変量): 税込にしても数量の合計は変わらない
(ヒント: リストの帰納法。cons の場合は `show l.qty + ... = l.qty + ...` で展開してから `rw [ih]`) -/
theorem totalQty_addTax (ls : List Line) : totalQty (ls.map addTax) = totalQty ls := by
  sorry

/-- ゴールド会員は 100円ごとに2ポイント -/
def goldPoints (amount : Nat) : Nat := amount / 100 * 2

/-- 演習9-4 (単調性) -/
theorem goldPoints_mono (a b : Nat) (h : a ≤ b) : goldPoints a ≤ goldPoints b := by
  sorry

/-- 演習9-5 (範囲): 割引率は 50% までなので、割引後でも半額以上になる
(ヒント: `50 ≤ 100 - capRate r` を示し、`Nat.mul_le_mul_left` と `Nat.div_le_div_right` で
`p * 50 / 100 ≤ p * (100 - capRate r) / 100` を作ってから omega) -/
theorem half_le_discounted (p r : Nat) : p / 2 ≤ discounted p r := by
  sorry

/-- 演習9-6 (別ルート): 明細ごとに切り捨てると、合計で計算するより税額は大きくならない -/
theorem tax_split_le (a b : Nat) : tax a + tax b ≤ tax (a + b) := by
  sorry

/-- 演習9-7 (別ルート): ただし差は 1円以内 -/
theorem tax_split_diff (a b : Nat) : tax (a + b) ≤ tax a + tax b + 1 := by
  sorry

/-!
## 考えてみよう

- 逆向きの往復 `(Rank.fromCode s).map Rank.toCode = some s` はすべての `s` で成り立つか。
  成り立たないなら、どんな条件を付ければ成り立つか
- 演習9-7 は「明細が2行」の場合。明細が n 行なら差は最大いくらになるか。
  それを定理として書けるか（帰納法を使う）
- 単調性・範囲・冪等の3つを満たしても、計算が「正しい」とは限らない。
  たとえば `capRate r := 0` も3つを満たす。正しさを言い切るには何が要るか（→ 第10章）
-/

end Ch09
