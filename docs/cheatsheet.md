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

## 詰まったとき

- Infoview でゴールと仮定を必ず確認する
- `exact?` を書くと、ゴールを閉じる補題を探してくれる
- `#check @Nat.add_comm` のように補題の型を確認する
- いったん `sorry` で飛ばして、全体の流れを先に組み立てる
