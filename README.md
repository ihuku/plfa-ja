# Programming Language Foundations in Agda 日本語版

[Programming Language Foundations in Agda](https://plfa.github.io/)（PLFA）は、証明支援系 Agda を使ってプログラミング言語理論を学ぶ入門書です。このリポジトリでは、Philip Wadler、Wen Kokke、Jeremy G. Siek による原著の非公式日本語訳を公開しています。

[日本語版の目次](web/TableOfContents.md) · [「自然数」を読む](src/plfa/part1/Naturals.lagda.md) · [英語版](https://plfa.github.io/)

## 読み方

本文は GitHub 上でそのまま読めます。現在は第1部「論理的基礎」の「自然数」を翻訳中です。

演習に取り組むときは、[原著の環境構築ガイド](https://plfa.github.io/GettingStarted/) を参考に Agda を用意してください。`src/plfa/` 以下の各章は、本文と Agda のコードを一つにまとめたファイルです。たとえば「自然数」は、リポジトリのルートから次のコマンドで型検査できます。

```sh
agda --no-libraries -i src src/plfa/part1/Naturals.lagda.md
```

## 翻訳への参加

誤訳や誤植に気づいたら、該当する章と箇所を [Issues](https://github.com/ihuku/plfa-ja/issues) でお知らせください。修正の際は[翻訳方針](AGENTS.md)と[作業計画](PLAN.md)を参照してください。

## 出典とライセンス

[原著のソース](https://github.com/plfa/plfa.github.io)をもとに本文と演習を日本語に翻訳し、[補助教材](extras/)を別途作成しています。原著、日本語訳、補助教材には [CC BY 4.0](LICENSE) が適用されます。
