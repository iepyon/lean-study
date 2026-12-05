# Lean 4 学習リポジトリ

Lean 4 を「関数型プログラミング言語」と「定理証明支援系」の両面から、手を動かして学ぶためのリポジトリです。
各章は **解説 → 例 → 演習（`sorry` を埋める）** の構成になっていて、解答は `Solutions/` にあります。

## 対象と目安

- **対象:** 何かしらのプログラミング言語を書いたことがある人。数学の証明の経験は要りません
- **ゴール:** 「テストで確かめる」だけでなく「証明で保証する」ことを、業務に近い例で体験する
- **時間の目安:** 1章あたり 30分〜1時間。第1・2部（8章）で 1〜2週間、全14章で 3〜4週間ほど（1日1時間の場合）

困ったときは次の3つを見てください。

- [`docs/glossary.md`](docs/glossary.md) : 用語集（型、命題、ゴール、不変条件 など）
- [`docs/cheatsheet.md`](docs/cheatsheet.md) : タクティク早見表、よくあるエラーと対処、詰まったときの手順
- [`docs/why-lean.md`](docs/why-lean.md) : Lean の特徴と、テストとの違い

## セットアップ

1. **elan（Lean のバージョン管理ツール）をインストール**
   - macOS / Linux: `curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`
   - Windows: [公式手順](https://lean-lang.org/install/) を参照
2. **VS Code + 拡張機能「Lean 4」(`leanprover.lean4`) をインストール**
3. このリポジトリを開いてビルド

```sh
lake build
```

初回はツールチェーン（`lean-toolchain` で指定したバージョン）が自動でダウンロードされます。
新しいバージョンを使いたい場合は `lean-toolchain` を書き換えてください。

## 進め方

1. `LeanStudy/Ch01Basics.lean` から順番に開く
2. VS Code 右側の **Infoview** で、`#eval` の結果や証明のゴールを見ながら読む
3. 演習の `sorry` を自分のコードや証明に置き換える
4. 黄色の波線（`sorry` の警告）が消えれば完成
5. 詰まったら [`docs/cheatsheet.md`](docs/cheatsheet.md) の「詰まったときの手順」、それでもだめなら `Solutions/` を見る

> 証明の章（第5章以降）は、**読むだけでなく必ずカーソルを1行ずつ動かしてください。**
> Infoview でゴールが変わっていく様子を見ることが、いちばんの近道です。

> `sorry` が残っていても `lake build` は警告だけで通ります。全部消せたら章クリアです。

## 章立て

前提知識は「何かしらのプログラミング言語を書いたことがある」程度です。数学の証明の経験は要りません。

### 第1部 プログラミングの基本

| 章 | ファイル | 内容 |
|---|---|---|
| 1 | `Ch01Basics.lean` | 値・関数・型、`#eval` と `#check` |
| 2 | `Ch02Inductive.lean` | 帰納型、パターンマッチ、`Option` |
| 3 | `Ch03Structures.lean` | 構造体、リストと再帰 |
| 4 | `Ch04TypeClasses.lean` | 型クラスとインスタンス（`+` を自分の型で使えるようにする） |

### 第2部 はじめての証明

| 章 | ファイル | 内容 |
|---|---|---|
| 5 | `Ch05OnePlusOne.lean` | 自然数を自分で作り、1 + 1 = 2 を定義から証明する。帰納法の入口 |
| 6 | `Ch06Propositions.lean` | 命題と証明、Bool と Prop の違い、∀ |
| 7 | `Ch07Tactics.lean` | タクティク。Infoview の読み方から始め、1つずつ前後のゴールを見ながら覚える |
| 8 | `Ch08Induction.lean` | 帰納法で自作関数の性質を証明する |

### 第3部 純粋関数の性質を証明する

| 章 | ファイル | 内容 |
|---|---|---|
| 9 | `Ch09PureProperties.lean` | 往復・冪等・不変量・単調性・範囲・別ルート（クーポンの順序、税の端数） |
| 10 | `Ch10SpecImpl.lean` | 仕様と高速な実装の一致、`generalizing`、全数検査との違い |

### 第4部 不変条件を守る（DDD）

| 章 | ファイル | 内容 |
|---|---|---|
| 11 | `Ch11TypeInvariants.lean` | 型に不変条件を埋め込む（Subtype、証明を持つ構造体、添字の証明） |
| 12 | `Ch12Aggregate.lean` | 在庫集約の各操作が不変条件を保つことを証明する |
| 13 | `Ch13Sequences.lean` | どんな操作列でも不変条件が保たれることを帰納法で証明する |
| 14 | `Ch14EventualConsistency.lean` | 結果整合性：参加申込と読み取りモデル。未配信イベントを含めた対応関係と冪等性 |

### 目的別の読み方

- **まず証明を体験したい:** 1〜3章 → 5章（1 + 1 = 2）→ 6〜8章。4章は5章で `+` を使うときに戻ってもよい
- **業務コードに活かしたい:** 1〜8章のあと、9章（純粋関数）→ 11〜14章（DDD）。10章は余裕があれば
- **数学寄りに進みたい:** 1〜8章のあと、下の Natural Number Game と Mathematics in Lean へ

Lean の特徴と、テストとの違いは [`docs/why-lean.md`](docs/why-lean.md) にまとめています。

## 進捗チェック

- [ ] 第1章 値・関数・型
- [ ] 第2章 帰納型とパターンマッチ
- [ ] 第3章 構造体と再帰
- [ ] 第4章 型クラス
- [ ] 第5章 1 + 1 = 2 を証明する
- [ ] 第6章 命題と証明
- [ ] 第7章 タクティク
- [ ] 第8章 帰納法
- [ ] 第9章 純粋関数の性質
- [ ] 第10章 仕様と実装の一致
- [ ] 第11章 型に不変条件を埋め込む
- [ ] 第12章 操作が不変条件を保つ
- [ ] 第13章 操作列と帰納法
- [ ] 第14章 結果整合性

## 次に読むもの

- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/) — プログラミング言語としての Lean
- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) — 定理証明の基礎
- [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4) — ブラウザで遊べる証明入門
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) — Mathlib を使った数学の形式化
- [Lean by Example（日本語）](https://lean-ja.github.io/lean-by-example/) — 日本語のリファレンス

タクティクの早見表は [`docs/cheatsheet.md`](docs/cheatsheet.md) にあります。

## 構成

```
.
├── LeanStudy/        # 各章の解説と演習（sorry を埋める）
├── Solutions/        # 演習の解答例
├── docs/             # 用語集・早見表・Lean の特徴まとめ
├── lakefile.toml     # ビルド設定
└── lean-toolchain    # Lean のバージョン指定
```

本リポジトリは Lean 本体（core）だけで動くようにしてあり、Mathlib には依存していません。
