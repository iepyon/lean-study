# Lean 4 早見表

## コマンド

| コマンド | 用途 |
|---|---|
| `#eval e` | 式を評価して表示 |
| `#check e` | 型を表示 |
| `#print name` | 定義の中身を表示 |
| `def` | 関数・値の定義 |
| `theorem` / `example` | 定理（名前あり / なし） |
| `inductive` / `structure` | 型の定義 |
| `class` / `instance` | 型クラスとそのインスタンス |
| `namespace X ... end X` | 名前空間 |
| `open X` | 名前空間 X の名前を短く使う |

## 記号の入力（VS Code）

| 記号 | 入力 | 意味 |
|---|---|---|
| `→` | `\to` | ならば / 関数型 |
| `∧` | `\and` | かつ |
| `∨` | `\or` | または |
| `¬` | `\not` | 否定 |
| `↔` | `\iff` | 同値 |
| `∀` | `\all` | すべての |
| `∃` | `\ex` | 存在する |
| `⟨ ⟩` | `\<` `\>` | 無名コンストラクタ |
| `≠` | `\ne` | 等しくない |
| `≤` | `\le` | 以下 |
| `·` | `\.` | 無名関数の引数 / 証明の箇条書き |

## ゴールの形 → 使うタクティク

| ゴールまたは仮定 | タクティク |
|---|---|
| ゴール `P → Q` / `¬P` / `∀ x, P x` | `intro h` |
| ゴール `P ∧ Q` / `P ↔ Q` | `constructor` |
| ゴール `P ∨ Q` | `left` / `right`、または `exact Or.inl h` |
| ゴール `∃ x, P x` | `exact ⟨値, 証明⟩` |
| 仮定 `h : P ∧ Q` | `cases h with \| intro hp hq => ...` |
| 仮定 `h : P ∨ Q` | `cases h with \| inl hp => ... \| inr hq => ...` |
| 仮定 `h : a = b` を使って書き換え | `rw [h]`（逆向きは `rw [← h]`） |
| ゴールがそのまま仮定と同じ | `exact h` / `assumption` |
| 計算すれば両辺が同じ | `rfl` / `decide` |
| 自然数・整数の線形な等式・不等式 | `omega` |
| 簡約で片付きそう | `simp` / `simp [補題]` |
| 再帰関数についての命題 | `induction x with ...` |
| 定義を1段展開して見たい | `show 展開後の形` / `unfold f` |
| ゴールに `if` がある | `split`（`next h => ...` で条件に名前を付ける） |
| ある条件が成り立つかどうかで場合分けしたい | `by_cases h : 条件` |
| 分かれたすべてのゴールに同じタクティクを使いたい | `tac1 <;> tac2` |
| 帰納法の仮定を別の値で使いたい | `induction xs generalizing acc with ...` |
| 有限の範囲の全数検査 | `decide`（例: `∀ n, n < 20 → ...`） |
| 雑多な等式・不等式・場合分け | `grind`（4.22.0 以降の自動証明） |

## 不変条件を書く道具

| 書き方 | 意味 |
|---|---|
| `{ n : Nat // n ≤ 100 }` | 条件を満たす値だけの型（Subtype） |
| `⟨50, by decide⟩` | Subtype の値（値と証明のペア） |
| `structure S where ... inv : a ≤ b` | 証明をフィールドに持つ構造体 |
| `if h : 条件 then ... else ...` | then 側で条件の証明 `h` を使える |
| `xs[i]` / `xs[i]?` | 範囲内の証明が必要な添字 / 証明なしなら Option |


## よくあるエラーと対処

| 表示 | 意味 | まずやること |
|---|---|---|
| `declaration uses 'sorry'`（黄色） | `sorry` が残っている | 演習ではこれが出発点。消せたら完成 |
| `unsolved goals` | 証明がまだ終わっていない | Infoview で残っているゴールを見て、続きのタクティクを書く |
| `no goals to be proved` / `no goals` | もう証明が終わっているのに、まだタクティクが書いてある | その行を消す |
| `type mismatch` | 渡したものの型が、期待されている型と違う | Infoview で「期待される型」と「実際の型」を見比べる |
| `unknown identifier 'xxx'` | その名前が見つからない | 綴り、`open` の有無、定義した章の `namespace` を確認する |
| `failed to synthesize` | 型クラスのインスタンスが見つからない | `deriving Repr` の付け忘れ（#eval のとき）や、`instance` の書き忘れを確認する |
| `omega could not prove the goal` | omega が扱えない形が含まれている | 掛け算 `x * y` などを `have` で補題にして手元に置く。`unfold` で定義を展開し忘れていないか見る |
| `The rfl tactic failed` | 計算しても両辺が同じにならない | 本当に計算だけで済むか考える。済まないなら帰納法や `omega` を使う |
| `tactic 'rewrite' failed, did not find instance of the pattern` | `rw` で書き換えたい形がゴールに見つからない | 書き換えたい形がゴールにそのまま現れているか確認する。`show` で形を整える |
| `fail to show termination` | 再帰が終わることを Lean が確かめられない | 再帰呼び出しの引数が、元より小さくなっているか確認する |

## 詰まったときの手順

1. Infoview でゴールと仮定を書き出す（紙に写すと整理しやすい）
2. 「迷ったら：ゴールの形を見る」表（第7章）で、試すタクティクを選ぶ
3. 関数の定義が絡むなら、`show` や `unfold` で定義を1段展開してみる
4. 公式（補題）が使えそうなら、`exact?` と書くと Lean が候補を探してくれる。`#check Nat.add_comm` で公式の中身を確認できる
5. それでもだめなら、その部分を `sorry` にして先へ進み、全体の流れを先に作る
6. 解答例（`Solutions/`）を見る。見たあとで、何も見ずにもう一度書いてみる
