/-!
# 第7章 タクティク

第6章では、証明を「関数」や「⟨_, _⟩」で直接組み立てた（項モード）。
慣れないうちは、完成形をいきなり書くのは難しい。

**タクティク** を使うと、証明を「1歩ずつの手順」として書ける。
`by` の後にタクティクを1行ずつ並べ、そのたびに Lean が「残りの課題」を見せてくれる。

## まず Infoview の読み方

VS Code で証明の行にカーソルを置くと、右側の Infoview に次のような表示が出る。

```
p q : Prop
hp : p          ← 仮定（手持ちの材料）
⊢ p ∧ q         ← ゴール（これから示すこと）
```

- `⊢` の **上** は、もう使ってよい事実（仮定）。`hp : p` は「p の証明 hp を持っている」という意味
- `⊢` の **右** は、まだ示していないこと（ゴール）
- タクティクを1つ実行するたびに、ゴールや仮定が変わる
- ゴールがなくなると「No goals」と表示され、証明完了

**この章の読み方:** 各例の `【前】` `【後】` のコメントは、その行の前後で Infoview に出る内容。
実際にカーソルを1行ずつ動かして、コメントと見比べながら進めよう。

## この章で覚えるタクティク（9個）

| 段階 | タクティク | ひとことで |
|---|---|---|
| 1 | `exact` | 手持ちの材料でゴールをぴったり閉じる |
| 2 | `intro` | ゴールの「ならば」の前半を、仮定に移す |
| 3 | `apply` | ゴールから逆算する |
| 4 | `constructor` | 「かつ」のゴールを2つに分ける |
| 5 | `cases` | 仮定の「かつ」「または」を分解する |
| 6 | `left` / `right` | 「または」のゴールで、どちらを示すか選ぶ |
| 7 | `rw` | 等式を使って書き換える |
| 8 | `omega` / `simp` / `decide` | 計算や数の大小は自動でおまかせ |
-/

namespace Ch07

-- 練習のため、使わない仮定もわざと置いている。その「未使用」の警告を出さない設定
set_option linter.unusedVariables false

/-!
## 1. exact : 手持ちの材料でゴールを閉じる

ゴールとまったく同じものを持っていれば、それを渡して終わり。
-/

example (p q : Prop) (hp : p) (hq : q) : p := by
  -- 【前】 hp : p,  hq : q  ⊢ p
  exact hp
  -- 【後】 No goals （hp がそのまま p の証明なので完了）

/-!
## 2. intro : 「ならば」をはがす

ゴールが `P → Q`（P ならば Q）のとき、
「P が成り立つと仮定して、Q を示せばよい」。これが `intro`。
-/

example (p : Prop) : p → p := by
  -- 【前】 ⊢ p → p
  intro hp
  -- 【後】 hp : p  ⊢ p   （「ならば」の前半 p が仮定 hp に移った）
  exact hp

-- `→` が2つあれば、intro に名前を2つ並べて一度にはがせる
example (p q : Prop) : p → q → p := by
  -- 【前】 ⊢ p → q → p
  intro hp hq
  -- 【後】 hp : p,  hq : q  ⊢ p
  exact hp

/-!
## 3. apply : ゴールから逆算する

`f : A → G`（A ならば G）を持っていて、ゴールが `G` のとき、
「A さえ示せば f で G が言える」。`apply f` でゴールが `A` に変わる。

例: 「雨が降る → 地面が濡れる」と「地面が濡れる → 滑りやすい」を知っていて、
「雨が降る → 滑りやすい」を示したい。
-/

theorem imp_trans (rain wet slippery : Prop)
    (h1 : rain → wet) (h2 : wet → slippery) : rain → slippery := by
  -- 【前】 h1 : rain → wet,  h2 : wet → slippery  ⊢ rain → slippery
  intro hr
  -- 【後】 hr : rain  ⊢ slippery
  apply h2
  -- 【後】 ⊢ wet       （滑りやすいと言うには、濡れていると示せばよい）
  apply h1
  -- 【後】 ⊢ rain      （濡れていると言うには、雨だと示せばよい）
  exact hr
  -- 雨なのは仮定 hr にある。完了

/-!
## 4. constructor : 「かつ」のゴールを2つに分ける

ゴールが `P ∧ Q` なら、P と Q を別々に示せばよい。
分かれたゴールは `·`（中黒。`\.` で入力）を先頭に付けて、1つずつ片付ける。
-/

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  -- 【前】 hp : p,  hq : q  ⊢ p ∧ q
  constructor
  -- 【後】 ゴールが2つになる
  --   1つ目: ⊢ p
  --   2つ目: ⊢ q
  · exact hp     -- 1つ目のゴール
  · exact hq     -- 2つ目のゴール

/-!
## 5. cases : 仮定を分解する

### 仮定が「かつ」のとき
`h : P ∧ Q` を持っていれば、P の証明と Q の証明を両方取り出せる。
-/

theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  -- 【前】 ⊢ p ∧ q → q ∧ p
  intro h
  -- 【後】 h : p ∧ q  ⊢ q ∧ p
  cases h with
  | intro hp hq =>
    -- 【後】 hp : p,  hq : q  ⊢ q ∧ p    （h が2つに分かれた）
    constructor
    · exact hq
    · exact hp

-- 補足: `h.1` で左側、`h.2` で右側を直接取り出すこともできる
example (p q : Prop) (h : p ∧ q) : q := by
  exact h.2

/-!
### 仮定が「または」のとき
`h : P ∨ Q` は「P か Q のどちらかが成り立つ」。どちらなのかはわからないので、
**両方の場合** について示す必要がある。
`inl` が左（P）の場合、`inr` が右（Q）の場合。
-/

theorem or_swap (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  -- 【前】 h : p ∨ q  ⊢ q ∨ p
  cases h with
  | inl hp =>
    -- 場合1: 【前】 hp : p  ⊢ q ∨ p
    right        -- 「または」の右側 p を示すことにする（次の節）
    exact hp
  | inr hq =>
    -- 場合2: 【前】 hq : q  ⊢ q ∨ p
    left         -- 左側 q を示すことにする
    exact hq

/-!
## 6. left / right : 「または」のゴールでどちらを示すか選ぶ

ゴールが `P ∨ Q` なら、どちらか一方を示せば十分。
`left` でゴールが `P` に、`right` でゴールが `Q` に変わる（上の or_swap で使った）。
-/

example (p q : Prop) (hq : q) : p ∨ q := by
  -- 【前】 hq : q  ⊢ p ∨ q
  right
  -- 【後】 hq : q  ⊢ q
  exact hq

/-!
## 7. rw : 等式で書き換える

`h : a = b` を持っていれば、ゴールの中の `a` を `b` に置き換えられる。
書き換えた結果、両辺が同じになれば自動で完了する。
-/

theorem rw_example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  -- 【前】 h1 : a = b,  h2 : b = c  ⊢ a = c
  rw [h1]
  -- 【後】 ⊢ b = c      （a を b に置き換えた）
  rw [h2]
  -- 【後】 ⊢ c = c → 両辺が同じなので自動で完了

-- 逆向き（b を a に）に書き換えたいときは `rw [← h]`（← は \l で入力）
example (a b : Nat) (h : a = b) : b + 1 = a + 1 := by
  -- 【前】 h : a = b  ⊢ b + 1 = a + 1
  rw [← h]
  -- 【後】 ⊢ a + 1 = a + 1 → 完了

/-!
## 8. 計算はおまかせ : omega / simp / decide

数や式の細かい計算を手で書き換えるのは大変。次の3つに任せられる。

| タクティク | 得意なこと | 例 |
|---|---|---|
| `omega` | 自然数・整数の `+` `-` `<` `≤` `=`（定数倍まで）。仮定も自動で使う | `x < y → x + 1 ≤ y` |
| `simp` | 既知の公式でゴールを簡単にする | `(xs ++ []).length = xs.length` |
| `decide` | 変数のない、計算すれば決まる命題 | `7 * 6 = 42` |

うまくいかなかったら、エラーを読んで別のものを試せばよい。
-/

theorem omega_example (x y : Nat) (h : x < y) : x + 1 ≤ y := by
  omega     -- 仮定 h も自動で使ってくれる

theorem simp_example (xs : List Nat) : (xs ++ []).length = xs.length := by
  simp      -- 「空リストをつなげても変わらない」という公式を知っている

theorem decide_example : 7 * 6 = 42 := by
  decide    -- 実際に計算して確かめる

/-!
## 迷ったら：ゴールの形を見る

| ゴールの形 | まず試す |
|---|---|
| 仮定とまったく同じ | `exact 仮定の名前` |
| `P → Q` | `intro h` |
| `P ∧ Q` | `constructor` |
| `P ∨ Q` | `left` か `right` |
| 数の等式・不等式 | `omega` |
| 持っている等式で置き換えられそう | `rw [h]` |

| 仮定の形 | まず試す |
|---|---|
| `h : P ∧ Q` | `cases h with \| intro hp hq => ...`（または `h.1` `h.2`） |
| `h : P ∨ Q` | `cases h with \| inl hp => ... \| inr hq => ...` |
| `h : P → G` でゴールが `G` | `apply h` |

## 演習

易しい順に並んでいる。すべて `by` から始めるタクティク証明で書こう。
各行の後で Infoview を見て、ゴールがどう変わったかを確かめながら進めること。
-/

/-- 演習7-1 (exact): 仮定にあるものを渡すだけ -/
theorem ex7_1 (p q : Prop) (hp : p) (hq : q) : q := by
  sorry

/-- 演習7-2 (intro): ヒント `intro hp hq` のあと exact -/
theorem ex7_2 (p q : Prop) : p → q → q := by
  sorry

/-- 演習7-3 (apply): ヒント `apply hqr` → `apply hpq` → `exact hp` -/
theorem ex7_3 (p q r : Prop) (hpq : p → q) (hqr : q → r) (hp : p) : r := by
  sorry

/-- 演習7-4 (constructor): ヒント constructor のあと `·` を2つ -/
theorem ex7_4 (p q : Prop) (hp : p) (hq : q) : q ∧ p := by
  sorry

/-- 演習7-5 (left/right): ヒント どちらを示せばよいか、仮定を見て決める -/
theorem ex7_5 (p q : Prop) (hp : p) : p ∨ q := by
  sorry

/-- 演習7-6 (rw): ヒント `rw [h]` -/
theorem ex7_6 (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  sorry

/-- 演習7-7 (omega) -/
theorem ex7_7 (n : Nat) (h : n > 5) : n ≠ 3 := by
  sorry

/-- 演習7-8 (cases): ∧ の組み替え
(ヒント: intro → cases で h を分解 → さらに右側も cases → constructor) -/
theorem ex7_8 (p q r : Prop) : p ∧ (q ∧ r) → (p ∧ q) ∧ r := by
  sorry

/-- 演習7-9 (対偶): 第6章の演習と同じ命題をタクティクで。
`¬q` は `q → False` のこと。なので `intro` で3つ名前を付けられる
(ヒント: `intro hpq hnq hp` すると、ゴールは False。
hnq に q の証明を渡せば False が作れる → `exact hnq (hpq hp)`) -/
theorem ex7_9 (p q : Prop) : (p → q) → ¬q → ¬p := by
  sorry

/-- 演習7-10 (発展): ∨ と ∧ の組み合わせ
(ヒント: intro → cases で ∧ を分解 → p ∨ q を cases で場合分け → 各場合で left/right) -/
theorem ex7_10 (p q r : Prop) : (p ∨ q) ∧ r → (p ∧ r) ∨ (q ∧ r) := by
  sorry

/-- 演習7-11 (発展): 公式を使った書き換え (ヒント: `rw [List.length_append]` のあと omega) -/
theorem ex7_11 (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  sorry

end Ch07
