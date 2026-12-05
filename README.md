# Lean 4 学習リポジトリ

Lean 4 を「関数型プログラミング言語」と「定理証明支援系」の両面から、手を動かして学ぶためのリポジトリです。
各章は **解説 → 例 → 演習（`sorry` を埋める）** の構成になっていて、解答は `Solutions/` にあります。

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
4. 黄色の波線（`sorry` の警告）が消えれば完成。詰まったら `Solutions/` を見る

> `sorry` が残っていても `lake build` は警告だけで通ります。全部消せたら章クリアです。

## 章立て

| 章 | ファイル | 内容 |
|---|---|---|
| 1 | `Ch01Basics.lean` | 値・関数・型、`#eval` と `#check` |
| 2 | `Ch02Inductive.lean` | 帰納型、パターンマッチ、`Option` |
| 3 | `Ch03Structures.lean` | 構造体、リストと再帰 |
| 4 | `Ch04TypeClasses.lean` | 型クラスとインスタンス |
| 5 | `Ch05Propositions.lean` | 命題と証明（項モード）、カリー＝ハワード対応 |
| 6 | `Ch06Tactics.lean` | タクティク（`intro` `exact` `cases` `rw` `simp` `omega`） |
| 7 | `Ch07Induction.lean` | 帰納法で自作関数の性質を証明する |
| 8 | `Ch08TypeInvariants.lean` | 型に不変条件を埋め込む（Subtype、証明を持つ構造体、添字の証明） |
| 9 | `Ch09Aggregate.lean` | 在庫集約の各操作が不変条件を保つことを証明する |
| 10 | `Ch10Sequences.lean` | どんな操作列でも不変条件が保たれることを帰納法で証明する |
| 11 | `Ch11SpecImpl.lean` | 仕様と高速な実装が一致することを証明する。全数検査との違い |
| 12 | `Ch12EventualConsistency.lean` | 結果整合性：参加申込と読み取りモデル。未配信イベントを含めた対応関係と冪等性 |

1〜4章がプログラミング、5〜7章が定理証明、8〜12章が「不変条件をテストではなく証明で保証する」実践編です。証明だけに興味がある場合でも、1〜3章は前提知識として目を通しておくのがおすすめです。

Lean の特徴と、テストとの違いは [`docs/why-lean.md`](docs/why-lean.md) にまとめています。

## 進捗チェック

- [ ] 第1章 値・関数・型
- [ ] 第2章 帰納型とパターンマッチ
- [ ] 第3章 構造体と再帰
- [ ] 第4章 型クラス
- [ ] 第5章 命題と証明
- [ ] 第6章 タクティク
- [ ] 第7章 帰納法
- [ ] 第8章 型に不変条件を埋め込む
- [ ] 第9章 操作が不変条件を保つ
- [ ] 第10章 操作列と帰納法
- [ ] 第11章 仕様と実装の一致
- [ ] 第12章 結果整合性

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
├── docs/             # 特徴まとめ（why-lean.md）と早見表
├── lakefile.toml     # ビルド設定
└── lean-toolchain    # Lean のバージョン指定
```

本リポジトリは Lean 本体（core）だけで動くようにしてあり、Mathlib には依存していません。
