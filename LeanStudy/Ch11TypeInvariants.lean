/-!
# 第11章 型に不変条件を埋め込む

テストは「不正な値が来たら検出する」。Lean では一歩進めて、
**不正な値をそもそも作れない型** を定義できる。

道具は2つ。
- **Subtype** `{ x : α // p x }` : 「条件 p を満たす α の値」の型。
  値と「条件を満たす証明」のペアで、実行時には値だけになる（コストなし）
- **証明を持つ構造体** : フィールドに「不変条件の証明」を入れる

証明を渡さないと値を作れないので、チェックの書き忘れが **コンパイルエラー** になる。
-/

namespace Ch11

/-! ## Subtype -/

-- `abbrev` は型や関数に「別名」を付ける def。中身が常に透けて見えるので、
-- EvenNat を Subtype としてそのまま扱える（.val などが使える）
abbrev EvenNat := { n : Nat // n % 2 = 0 }

-- 値と「条件を満たす証明」の組で作る。`by decide` は 4 % 2 = 0 を計算で確かめる
def four : EvenNat := ⟨4, by decide⟩
-- def three : EvenNat := ⟨3, by decide⟩   -- エラー: 3 % 2 = 0 は成り立たない

#eval four.val        -- 4
#eval four.val + 1    -- 5 (中身はただの Nat として使える)

/-! ## 証明を持つ構造体 : 在庫

不変条件「引当数 reserved は 実在庫 onHand を超えない」を型に組み込む。 -/

structure Stock where
  onHand : Nat
  reserved : Nat
  inv : reserved ≤ onHand      -- 不変条件の証明

def empty : Stock := { onHand := 0, reserved := 0, inv := Nat.le_refl 0 }

/-- 入荷: 実在庫が増えるだけなので、常に不変条件を保つ。
`inv := by ...` の部分で「新しい値でも不変条件が成り立つ」ことを証明している。
- `have := s.inv` : 元の s の不変条件（s.reserved ≤ s.onHand）を手元に置く（名前を省くと this になる）
- `;` : タクティクを1行に並べる区切り
- `omega` : 「s.reserved ≤ s.onHand なら s.reserved ≤ s.onHand + n」を計算で示す -/
def Stock.receive (s : Stock) (n : Nat) : Stock :=
  { onHand := s.onHand + n
    reserved := s.reserved
    inv := by have := s.inv; omega }

/-- 引当: 条件を満たすときだけ成功する。
`if h : 条件` と書くと、then 側で条件の証明 `h` が使える。 -/
def Stock.reserve (s : Stock) (n : Nat) : Option Stock :=
  if h : s.reserved + n ≤ s.onHand then
    some { onHand := s.onHand, reserved := s.reserved + n, inv := h }
  else
    none

/- チェックを書き忘れるとどうなるか:

def Stock.reserveBad (s : Stock) (n : Nat) : Stock :=
  { onHand := s.onHand, reserved := s.reserved + n, inv := by omega }
  -- エラー: s.reserved + n ≤ s.onHand は証明できない

ガード節の書き忘れを、テストではなくコンパイラが見つける。 -/

-- reserve は Option Stock を返すので、`.map (·.reserved)` で中の引当数だけ取り出して表示する
#eval ((empty.receive 10).reserve 3).map (·.reserved)    -- some 3
#eval ((empty.receive 10).reserve 30).map (·.reserved)   -- none

/-! ## 添字の範囲を証明で保証する

`xs[i]` は「i が範囲内」という証明を要求する。証明がなければコンパイルできないので、
範囲外アクセスの例外は起こらない。
`#[10, 20, 30]` は Array（配列）の書き方。List と違い、添字で速くアクセスできる。 -/

def third (xs : Array Nat) (h : 2 < xs.size) : Nat := xs[2]   -- h が自動で使われる

def thirdOpt (xs : Array Nat) : Option Nat := xs[2]?          -- 証明がなければ Option で受ける

#eval third #[10, 20, 30] (by decide)   -- 30
#eval thirdOpt #[10]                    -- none

/-! ## 演習 -/

/-- 0〜100 のパーセント値 -/
abbrev Percent := { n : Nat // n ≤ 100 }

/-- 演習11-1: 50% を表す値を作る -/
def fifty : Percent := sorry

/-- 演習11-2: 2つのパーセントを足す。100 を超えたら 100 にする
(ヒント: `min x 100` と `Nat.min_le_right`) -/
def Percent.addClamp (a b : Percent) : Percent := sorry

-- #eval (Percent.addClamp fifty fifty).val   -- 100

/-- 演習11-3: 引当の解除。解除数 n が引当数以下のときだけ成功する -/
def Stock.release (s : Stock) (n : Nat) : Option Stock := sorry

/-- 演習11-4: 出荷。引当済みの n 個を出荷し、実在庫と引当数を両方 n 減らす。
n が引当数以下のときだけ成功する -/
def Stock.ship (s : Stock) (n : Nat) : Option Stock := sorry

/-- 演習11-5: 空でないリストの先頭。`h` があるので Option を返さなくてよい
(ヒント: 空リストの場合は `absurd rfl h` で「ありえない」と示す) -/
def safeHead (xs : List Nat) (h : xs ≠ []) : Nat := sorry

-- #eval safeHead [7, 8, 9] (by simp)   -- 7

end Ch11
