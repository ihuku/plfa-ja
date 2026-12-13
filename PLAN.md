# 翻訳計画とレビュー記録

[作業ルール](AGENTS.md) に従い、節ごとに訳文を確認する。翻訳の確認と Agda の実行結果は別々に記録する。

## 第1部　論理的基礎

[原著の固定版](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116/src/plfa/part1) を基準に、[全10章](web/TableOfContents.md)を翻訳した。各章を翻訳担当とは別の担当が原文と照合した。

| 章 | 演習見出し | Agda ブロック |
|---|---:|---:|
| Naturals | 6 | 23 |
| Induction | 10 | 21 |
| Relations | 10 | 38 |
| Equality | 2 | 34 |
| Isomorphism | 3 | 25 |
| Connectives | 7 | 47 |
| Negation | 5 | 24 |
| Quantifiers | 10 | 24 |
| Decidable | 6 | 42 |
| Lists | 22 | 71 |
| 合計 | 81 | 349 |

### レビューと検査

- Decidable の含意の否定が「一つ目が成り立ち、二つ目が成り立たない」ことを明示した。Connectives の単位型の説明で積の成分数を明確にし、Lists の map の説明では「終域」を用いた。修正後に再確認した。
- Quantifiers の偶奇の証明では説明中の変数名をコードに合わせた。Decidable の反映による証明では不等式の判定を「決定手続き」と訳した。演算の性質は「結合律」「交換律」「分配律」に統一した。
- 見出しの階層、演習名・難易度、明示的な節 ID、Agda コード全体を原著と照合した。第1部の章間リンク38件は日本語版に向け、節の参照先も確認した。未訳の章への参照は英語版に向けた。
- Naturals 本文の組み込み指定と重複する指定を extras/Check.agda から削除した。標準ライブラリが必要になったため実行手順を更新した。

## 次の作業

作業環境に Agda がなく、型検査は未実施。Agda 2.7.0 と固定版指定の標準ライブラリで以下を実行し、[補助教材](extras/README.md)も確認する。次の翻訳範囲は第2部の Lambda 冒頭。

```sh
for chapter in src/plfa/part1/*.lagda.md; do
  agda -l standard-library -i src "$chapter" || exit 1
done
```

## 構成の見直し

原著に合わせ、章を src/plfa/part1/ に移し、モジュール名を plfa.part1.Naturals に戻した。章の前後にあった翻訳範囲、出典、独自の補足は目次、README、extras/ に分けた。構成子の列挙も原著の形式に戻した。
独立レビューの指摘に従い、演習見出しに原著の識別子 `{#seven}` を復元した。Agda の全3ブロックは固定版と完全一致。agda コマンドがないため、移動後の型検査は未実施。

## 初回レビュー記録　自然数の冒頭から演習 seven の再読み込み手順まで

- [原著の固定版](https://github.com/plfa/plfa.github.io/blob/e5cf3cfc81b95c09e3a648aee5012722ad80f116/src/plfa/part1/Naturals.lagda.md) と [初回の試訳](https://github.com/ihuku/plfa-ja/blob/940214e930fb5bf82eed99cdb30f62260e4b5419/Naturals.lagda.md)
- 独立レビューで見つかった省略を補った。星の数、自然数の個数の比較、型判断、基底と帰納の二つの場合、数字の略記、演習区分を復元した。Emacs の手順を訳注から本文に戻した。
- 表示上の変更として、構成子で書いた値と略記を表にまとめた。単独で読み込めるようモジュール名を plfa.part1.Naturals から Naturals に変更した。Check.agda は日本語版の追加教材。
- 再レビューでこの範囲の翻訳を承認。冒頭の助詞の重複もレビュー提案に沿って修正した。
- コード全3ブロックは上記のモジュール名を除き原著と一致。作業環境に agda がないため、本文の型検査と Check.agda の動作確認は未実施。[確認手順](extras/README.md)を参照。
