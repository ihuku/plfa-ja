# 演習 seven の答え合わせ

[自然数](../src/plfa/part1/Naturals.lagda.md)の演習用に日本語版で追加したファイルです。リポジトリのルートから実行します。

```sh
agda -l standard-library -i src -i extras extras/Check.agda
```

初期値の `zero` でも自然数という型は満たしますが、[Check.agda](Check.agda) は値が 7 と等しいことまで検査するため、初期状態では等式の証明で失敗します。本文の `seven` を `zero` と `suc` で書き直して保存し、再実行してください。検査するのは値だけで、書き方は判定しません。
