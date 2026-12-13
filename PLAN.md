# 翻訳計画とレビュー記録

[作業ルール](AGENTS.md) に従い、節ごとに訳文を確認する。翻訳の確認と Agda の実行結果は別々に記録する。

## 次の作業

1. [自然数](src/plfa/part1/Naturals.lagda.md) の「Unpacking the inference rules」から再開し、次の「Unpacking the Agda definition」までを訳す。
2. 自然数の章を最後まで進める。原著で自然数の組み込み設定が現れたら、extras/Check.agda の重複設定を見直す。
3. 第1部の Induction、Relations、Equality の順に進む。

## 構成の見直し

原著に合わせ、章を src/plfa/part1/ に移し、モジュール名を plfa.part1.Naturals に戻した。章の前後にあった翻訳範囲、出典、独自の補足は目次、README、extras/ に分けた。構成子の列挙も原著の形式に戻した。
独立レビューの指摘に従い、演習見出しに原著の識別子 `{#seven}` を復元した。Agda の全3ブロックは固定版と完全一致。agda コマンドがないため、移動後の型検査は未実施。

## 初回レビュー記録　自然数の冒頭から演習 seven の再読み込み手順まで

- [原著の固定版](https://github.com/plfa/plfa.github.io/blob/e5cf3cfc81b95c09e3a648aee5012722ad80f116/src/plfa/part1/Naturals.lagda.md) と [初回の試訳](https://github.com/ihuku/plfa-ja/blob/940214e930fb5bf82eed99cdb30f62260e4b5419/Naturals.lagda.md)
- 独立レビューで見つかった省略を補った。星の数、自然数の個数の比較、型判断、基底と帰納の二つの場合、数字の略記、演習区分を復元した。Emacs の手順を訳注から本文に戻した。
- 表示上の変更として、構成子で書いた値と略記を表にまとめた。単独で読み込めるようモジュール名を plfa.part1.Naturals から Naturals に変更した。Check.agda は日本語版の追加教材。
- 再レビューでこの範囲の翻訳を承認。冒頭の助詞の重複もレビュー提案に沿って修正した。
- コード全3ブロックは上記のモジュール名を除き原著と一致。作業環境に agda がないため、本文の型検査と Check.agda の動作確認は未実施。[確認手順](extras/README.md)を参照。
