# 自然数（Naturals） 第1回

[原文](https://plfa.github.io/Naturals/) の冒頭から演習 seven までの抄訳。独立して試せるようモジュール名を変更した。

```agda
module Naturals where
```

夜空には数えきれないほどの星がある。それでも星の数は有限だ。自然数のほうは、星を全部数え終えたあとにも、まだ無限に残っている。

## 自然数は帰納的データ型

0、1、2、3、……。自然数の型を ℕ と書く。たとえば「2 は ℕ 型の値だ」を Agda では `2 : ℕ` と書く。

無限にある自然数を定義するには、次の二つの推論規則で足りる。

    --------
    zero : ℕ

    m : ℕ
    ---------
    suc m : ℕ

横線の上が前提、下が結論だ。最初の規則には前提がない。だから出発点として、すぐに zero が自然数だとわかる。次の規則は、m が自然数なら、その次の数 suc m も自然数だと述べている。

Agda ではこう書く。

```agda
data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ
```

ℕ がいま定義した型の名前で、zero と suc がその構成子（constructor）だ。suc は successor（後者）の略で、自然数を一つ受け取り、その次の自然数を返す。

自然数を作る方法はこの二つに限られる。そこで zero から始めて、順に suc を適用してみよう。

| 数字での略記 | 構成子で書いた値 |
|---|---|
| 0 | `zero` |
| 1 | `suc zero` |
| 2 | `suc (suc zero)` |
| 3 | `suc (suc (suc zero))` |

## 演習 seven

7 を略さずに書こう。下の仮の答えは型検査に通るが、値が違う。

```agda
seven : ℕ
seven = zero
```

**補足**　上の最後の行だけを書き換えて保存しよう。Emacs なら C-c C-l で再読み込みする。なぜ最初の答えも型検査に通ったのだろう。型宣言が何を要求しているか、声に出して読んでみよう。

答え合わせは README.md を参照。次は原文の “Unpacking the inference rules” から。

原著 Programming Language Foundations in Agda（Philip Wadler, Wen Kokke, Jeremy G. Siek）。[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。訳文と補足も同条件。
