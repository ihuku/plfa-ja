# Programming Language Foundations in Agda 日本語版

Philip Wadler、Wen Kokke、Jeremy G. Siek による [PLFA](https://plfa.github.io/) の非公式日本語訳です。現在は第1章「自然数」の冒頭から演習 seven までの抄訳です。

[第1章を読む](Naturals.lagda.md) ｜ [原文](https://plfa.github.io/Naturals/) ｜ [演習の確認用コード](Check.agda)

[公式目次](https://plfa.github.io/) ｜ [環境構築](https://plfa.github.io/GettingStarted/) ｜ [原著ソース](https://github.com/plfa/plfa.github.io)

## 最初の演習

Agda がなくても Naturals.lagda.md を開けば演習まで読める。実行には公式案内に合わせて Agda 2.7.0 を想定。この回は外部の標準ライブラリ不要。展開した plfa-ja ディレクトリで次を順に試す。

1. 編集前に `agda --no-libraries Naturals.lagda.md` を実行。型検査は通るはずだ。
2. `agda --no-libraries Check.agda` を実行。初期値は 0 なので、check の証明で 0 と 7 が一致しないというエラーが出るのが想定どおりの動作。
3. Naturals.lagda.md の seven を書き換え、保存して 2 を再実行。エラーが消えたら完了。数字の 7 を直接書かず、zero と suc だけを使うこと。

Check.agda は日本語版の追加教材。数字を ℕ として扱う設定を加え、seven が計算によって 7 と等しくなることを refl で確かめる。構成子の使い方までは採点しない。

## 続きを作るとき

まず Naturals の残り、次に Induction（数学的帰納法）、Relations（関係）、Equality（等式推論）へ進む。学習記録には「最後に終えた演習」「自分の解答」「まだ説明できないこと」を残す。

原著を取得する場合は別のディレクトリで次を実行し、表示されたコミットを翻訳の基準として記録する。

```sh
git clone --depth 1 https://github.com/plfa/plfa.github.io plfa
cd plfa
git submodule update --init
git rev-parse HEAD
```

以降は src/plfa/part1/Naturals.lagda.md などの作業コピーで本文と設問を訳し、モジュール名・コード・演習名は維持する。訳注には「補足」と付ける。訳文と自分の解答は別の Git ブランチで管理する。原著には後で自然数の組み込み設定が登場するため、今回の独立教材の Check.agda は移植しない。

原著 Programming Language Foundations in Agda（Philip Wadler, Wen Kokke, Jeremy G. Siek）。原著と本教材は [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。本教材は非公式の部分訳・改編。
