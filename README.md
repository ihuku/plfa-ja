# Programming Language Foundations in Agda 日本語版

Philip Wadler、Wen Kokke、Jeremy G. Siek による [PLFA](https://plfa.github.io/) の非公式日本語訳です。現在は第1章「自然数」の冒頭から演習 seven までの翻訳です。

[第1章を読む](Naturals.lagda.md) ｜ [原文](https://plfa.github.io/Naturals/) ｜ [演習の確認用コード](Check.agda)

[公式目次](https://plfa.github.io/) ｜ [環境構築](https://plfa.github.io/GettingStarted/) ｜ [原著ソース](https://github.com/plfa/plfa.github.io)

## 最初の演習

Agda がなくても Naturals.lagda.md を開けば演習まで読める。実行には公式案内に合わせて Agda 2.7.0 を想定。この回は外部の標準ライブラリ不要。リポジトリのルートである plfa-ja ディレクトリで次を順に試す。

1. 編集前に `agda --no-libraries Naturals.lagda.md` を実行。型検査は通るはずだ。
2. `agda --no-libraries Check.agda` を実行。初期値は 0 なので、check の証明で 0 と 7 が一致しないというエラーが出るのが想定どおりの動作。
3. Naturals.lagda.md の seven を書き換え、保存して 2 を再実行。エラーが消えたら完了。数字の 7 を直接書かず、zero と suc だけを使うこと。

Check.agda は日本語版の追加教材。数字を ℕ として扱う設定を加え、seven が計算によって 7 と等しくなることを refl で確かめる。構成子の使い方までは採点しない。

## 翻訳の進め方

[作業計画とレビュー記録](PLAN.md) ｜ [作業ルール](AGENTS.md)

訳文と個人の解答は別に管理する。公開リポジトリには個人の学習記録や解答を含めない。

原著 Programming Language Foundations in Agda（Philip Wadler, Wen Kokke, Jeremy G. Siek）。原著と本教材は [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。本教材は非公式の部分訳・改編。
