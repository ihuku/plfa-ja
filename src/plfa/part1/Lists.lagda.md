---
title     : "Lists: リストと高階関数"
permalink : /Lists/
---

```agda
module plfa.part1.Lists where
```

この章ではリストというデータ型を取り上げる。これまでに身につけたさまざまな手法をさらに多くの例で試し、多相型や高階関数の例も見ていこう。

# インポート

```agda
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong)
open Eq.≡-Reasoning
open import Data.Bool using (Bool; true; false; T; _∧_; _∨_; not)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using
  (+-assoc; +-identityˡ; +-identityʳ; *-assoc; *-identityˡ; *-identityʳ; *-distribʳ-+)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Data.Product using (_×_; ∃; ∃-syntax) renaming (_,_ to ⟨_,_⟩)
open import Function using (_∘_)
open import Level using (Level)
open import plfa.part1.Isomorphism using (_≃_; _⇔_)
```


# リスト

Agda ではリストを次のように定義する。

```agda
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infixr 5 _∷_
```

この定義を読み解いてみよう。`A` が集合なら `List A` も集合である。続く2行によると、`[]`（*nil*、ニルと読む）は `A` 型の要素からなるリストで、ふつう**空リスト**と呼ばれる。また、`_∷_`（*constructor* の略で *cons*、コンスと読む）は `A` 型の値と `List A` 型の値を受け取り、`List A` 型の値を返す。演算子 `_∷_` の優先順位は 5 で、右結合である。

例えば、次のように書くと、

```agda
_ : List ℕ
_ = 0 ∷ 1 ∷ 2 ∷ []
```

最初の三つの自然数からなるリストを表す。`_∷_` は右結合なので、この項は `0 ∷ (1 ∷ (2 ∷ []))` と解釈される。ここで `0` はリストの最初の要素で、**頭部**（head）と呼ぶ。`1 ∷ (2 ∷ [])` は残りの要素からなるリストで、**尾部**（tail）と呼ぶ。リストとは奇妙な生き物だ。頭と尾があって、その間には何もない。しかも、尾はそれ自体がまたリストなのだ！

すでに見たように、パラメータ付きの型の中には添字付きの型に書き換えられるものがある。上の定義を書き換えると次のようになる。

```agda
data List′ : Set → Set₁ where
  []′  : ∀ {A : Set} → List′ A
  _∷′_ : ∀ {A : Set} → A → List′ A → List′ A
```

二つの定義はほぼ同じだが、一つだけ違いがある。パラメータ付きの型なら結果を `Set` に置けるのに対し、この添字付きの型では技術的な理由から結果を `Set₁` に置かなければならない。

`List` の各構成子はパラメータを暗黙引数として受け取る。そこで、先ほどのリストは次のようにも書ける。

```agda
_ : List ℕ
_ = _∷_ {ℕ} 0 (_∷_ {ℕ} 1 (_∷_ {ℕ} 2 ([] {ℕ})))
```

ここでは暗黙のパラメータを明示的に与えた。

次のプラグマを加えると、

    {-# BUILTIN LIST List #-}

`List` 型が Haskell のリスト型に、構成子 `[]` と `_∷_` がそれぞれ nil と cons に対応することを Agda に伝えられる。これによってリストをより効率よく表現できる。


# リストの構文

次の定義を導入すると、リストをもっと手軽に書ける。

```agda
pattern [_] z = z ∷ []
pattern [_,_] y z = y ∷ z ∷ []
pattern [_,_,_] x y z = x ∷ y ∷ z ∷ []
pattern [_,_,_,_] w x y z = w ∷ x ∷ y ∷ z ∷ []
pattern [_,_,_,_,_] v w x y z = v ∷ w ∷ x ∷ y ∷ z ∷ []
pattern [_,_,_,_,_,_] u v w x y z = u ∷ v ∷ w ∷ x ∷ y ∷ z ∷ []
```

パターン宣言を使うのはこれが初めてだ。例えば3行目は、`[ x , y , z ]` が `x ∷ y ∷ z ∷ []` と同じ意味であると宣言している。これで前者の表記を、等式の左辺のパターンにも右辺の項にも使えるようになる。


# 連結

リストに対する最初の関数は `_++_` と書き、*append*（連結）と読む。

```agda
infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys  =  ys
(x ∷ xs) ++ ys  =  x ∷ (xs ++ ys)
```

連結は型 `A` を暗黙引数として取るので、**多相関数**（さまざまな型で使える関数）である。空リストの後ろにリストを連結すると、そのリスト自体が得られる。空でないリストの後ろに別のリストを連結すると、結果の頭部は元のリストの頭部と同じで、尾部は元のリストの尾部の後ろにもう一方のリストを連結したものになる。

二つのリストを連結した結果がどのように計算されるか、例を見てみよう。

```agda
_ : [ 0 , 1 , 2 ] ++ [ 3 , 4 ] ≡ [ 0 , 1 , 2 , 3 , 4 ]
_ =
  begin
    0 ∷ 1 ∷ 2 ∷ [] ++ 3 ∷ 4 ∷ []
  ≡⟨⟩
    0 ∷ (1 ∷ 2 ∷ [] ++ 3 ∷ 4 ∷ [])
  ≡⟨⟩
    0 ∷ 1 ∷ (2 ∷ [] ++ 3 ∷ 4 ∷ [])
  ≡⟨⟩
    0 ∷ 1 ∷ 2 ∷ ([] ++ 3 ∷ 4 ∷ [])
  ≡⟨⟩
    0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []
  ∎
```

二つのリストの連結にかかる時間は、最初のリストの要素数に比例する。


# 連結についての推論

リストについても、数の場合とほとんど同じように推論できる。連結が結合律を満たすことを証明しよう。

```agda
++-assoc : ∀ {A : Set} (xs ys zs : List A)
  → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs =
  begin
    ([] ++ ys) ++ zs
  ≡⟨⟩
    ys ++ zs
  ≡⟨⟩
    [] ++ (ys ++ zs)
  ∎
++-assoc (x ∷ xs) ys zs =
  begin
    (x ∷ xs ++ ys) ++ zs
  ≡⟨⟩
    x ∷ (xs ++ ys) ++ zs
  ≡⟨⟩
    x ∷ ((xs ++ ys) ++ zs)
  ≡⟨ cong (x ∷_) (++-assoc xs ys zs) ⟩
    x ∷ (xs ++ (ys ++ zs))
  ≡⟨⟩
    x ∷ xs ++ (ys ++ zs)
  ∎
```

第1引数に関する帰納法を使う。基底の場合は第1引数が `[]` で、計算するだけで示せる。帰納の場合は第1引数が `x ∷ xs` で、計算と帰納法の仮定を組み合わせて示せる。いつものように、帰納法の仮定は証明の再帰呼び出しで表す。ここでは `++-assoc xs ys zs` がそれに当たる。

Agda では[セクション](Induction.lagda.md#sections)が使えることを思い出そう。次の帰納法の仮定に `cong (x ∷_)` を適用すると、

    (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)

次の等式が得られる。

    x ∷ ((xs ++ ys) ++ zs) ≡ x ∷ (xs ++ (ys ++ zs))

これが証明に必要な等式である。

`[]` が `_++_` の左単位元でも右単位元でもあることも簡単に示せる。左単位元であることは定義からすぐにわかる。

```agda
++-identityˡ : ∀ {A : Set} (xs : List A) → [] ++ xs ≡ xs
++-identityˡ xs =
  begin
    [] ++ xs
  ≡⟨⟩
    xs
  ∎
```

右単位元であることは簡単な帰納法で示せる。

```agda
++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ [] =
  begin
    [] ++ []
  ≡⟨⟩
    []
  ∎
++-identityʳ (x ∷ xs) =
  begin
    (x ∷ xs) ++ []
  ≡⟨⟩
    x ∷ (xs ++ [])
  ≡⟨ cong (x ∷_) (++-identityʳ xs) ⟩
    x ∷ xs
  ∎
```

後で見るように、この三つの性質から、`_++_` と `[]` がリスト上で**モノイド**をなすことがわかる。

# 長さ

次の関数はリストの長さを求める。

```agda
length : ∀ {A : Set} → List A → ℕ
length []        =  zero
length (x ∷ xs)  =  suc (length xs)
```

この関数も暗黙のパラメータ `A` を取る。空リストの長さはゼロである。空でないリストの長さは、その尾部の長さに 1 を足した値である。

リストの長さを計算する例を見てみよう。

```agda
_ : length [ 0 , 1 , 2 ] ≡ 3
_ =
  begin
    length (0 ∷ 1 ∷ 2 ∷ [])
  ≡⟨⟩
    suc (length (1 ∷ 2 ∷ []))
  ≡⟨⟩
    suc (suc (length (2 ∷ [])))
  ≡⟨⟩
    suc (suc (suc (length {ℕ} [])))
  ≡⟨⟩
    suc (suc (suc zero))
  ∎
```

リストの長さを計算するのにかかる時間は、リストの要素数に比例する。

最後から二つ目の式では、単に `length []` と書くことはできず、`length {ℕ} []` と書かなければならない。`[]` には要素がないので、Agda が暗黙のパラメータを推論するのに十分な情報がないのだ。


# 長さについての推論

二つのリストを連結したリストの長さは、それぞれの長さの和に等しい。

```agda
length-++ : ∀ {A : Set} (xs ys : List A)
  → length (xs ++ ys) ≡ length xs + length ys
length-++ {A} [] ys =
  begin
    length ([] ++ ys)
  ≡⟨⟩
    length ys
  ≡⟨⟩
    length {A} [] + length ys
  ∎
length-++ (x ∷ xs) ys =
  begin
    length ((x ∷ xs) ++ ys)
  ≡⟨⟩
    suc (length (xs ++ ys))
  ≡⟨ cong suc (length-++ xs ys) ⟩
    suc (length xs + length ys)
  ≡⟨⟩
    length (x ∷ xs) + length ys
  ∎
```

証明には第1引数に関する帰納法を使う。基底の場合は第1引数が `[]` で、計算するだけで示せる。先ほどと同じく、Agda は `length` の暗黙の型パラメータを推論できないので、明示的に与える必要がある。帰納の場合は第1引数が `x ∷ xs` で、計算と帰納法の仮定を組み合わせて示せる。いつものように、帰納法の仮定を証明の再帰呼び出し（ここでは `length-++ xs ys`）で表し、合同性 `cong suc` を使って両辺に `suc` を施した等式を得る。


# 反転

連結を使うと、リストを逆順にする関数を簡単に定義できる。

```agda
reverse : ∀ {A : Set} → List A → List A
reverse []        =  []
reverse (x ∷ xs)  =  reverse xs ++ [ x ]
```

空リストを反転すると空リストになる。空でないリストを反転するには、尾部を反転したリストの後ろに、頭部だけを要素とするリストを連結する。

リストを反転する例を見てみよう。

```agda
_ : reverse [ 0 , 1 , 2 ] ≡ [ 2 , 1 , 0 ]
_ =
  begin
    reverse (0 ∷ 1 ∷ 2 ∷ [])
  ≡⟨⟩
    reverse (1 ∷ 2 ∷ []) ++ [ 0 ]
  ≡⟨⟩
    (reverse (2 ∷ []) ++ [ 1 ]) ++ [ 0 ]
  ≡⟨⟩
    ((reverse [] ++ [ 2 ]) ++ [ 1 ]) ++ [ 0 ]
  ≡⟨⟩
    (([] ++ [ 2 ]) ++ [ 1 ]) ++ [ 0 ]
  ≡⟨⟩
    (([] ++ 2 ∷ []) ++ 1 ∷ []) ++ 0 ∷ []
  ≡⟨⟩
    (2 ∷ [] ++ 1 ∷ []) ++ 0 ∷ []
  ≡⟨⟩
    2 ∷ ([] ++ 1 ∷ []) ++ 0 ∷ []
  ≡⟨⟩
    (2 ∷ 1 ∷ []) ++ 0 ∷ []
  ≡⟨⟩
    2 ∷ (1 ∷ [] ++ 0 ∷ [])
  ≡⟨⟩
    2 ∷ 1 ∷ ([] ++ 0 ∷ [])
  ≡⟨⟩
    2 ∷ 1 ∷ 0 ∷ []
  ≡⟨⟩
    [ 2 , 1 , 0 ]
  ∎
```

この方法でリストを反転するのにかかる時間は、リストの長さの**二乗**に比例する。反転するリストの長さを `n` とすると、`reverse` は長さ `1`、`2`、……、`n - 1` のリストのそれぞれに対して連結を行うことになる。連結にかかる時間は第1引数のリストの長さに比例し、`n - 1` までの数の和は `n * (n - 1) / 2` だからだ。（この和の公式はこの章の後の演習で確かめる。）

## 演習 `reverse-++-distrib`（推奨）

二つのリストを連結してから反転した結果が、後のリストを反転したものに、先のリストを反転したものを連結した結果と等しいことを示せ。

    reverse (xs ++ ys) ≡ reverse ys ++ reverse xs

```agda
-- Your code goes here
```


## 演習 `reverse-involutive`（推奨）

2回適用すると恒等関数と同じ働きをする関数を**対合**（involution）という。反転が対合であることを示せ。

    reverse (reverse xs) ≡ xs

```agda
-- Your code goes here
```


# より高速な反転

上の定義は推論しやすいが、リストの長さの二乗に比例する時間がかかるので、思いのほか効率が悪い。そこで、引数をもう一つ取るように反転を一般化してみよう。

```agda
shunt : ∀ {A : Set} → List A → List A → List A
shunt []       ys  =  ys
shunt (x ∷ xs) ys  =  shunt xs (x ∷ ys)
```

第1引数に関する再帰で定義している。第2引数は実際には**大きく**なるが、再帰の対象となる引数が**小さく**なるので問題ない。

`shunt` と `reverse` の間には次の関係がある。

```agda
shunt-reverse : ∀ {A : Set} (xs ys : List A)
  → shunt xs ys ≡ reverse xs ++ ys
shunt-reverse [] ys =
  begin
    shunt [] ys
  ≡⟨⟩
    ys
  ≡⟨⟩
    reverse [] ++ ys
  ∎
shunt-reverse (x ∷ xs) ys =
  begin
    shunt (x ∷ xs) ys
  ≡⟨⟩
    shunt xs (x ∷ ys)
  ≡⟨ shunt-reverse xs (x ∷ ys) ⟩
    reverse xs ++ (x ∷ ys)
  ≡⟨⟩
    reverse xs ++ ([ x ] ++ ys)
  ≡⟨ sym (++-assoc (reverse xs) [ x ] ys) ⟩
    (reverse xs ++ [ x ]) ++ ys
  ≡⟨⟩
    reverse (x ∷ xs) ++ ys
  ∎
```

第1引数に関する帰納法で証明する。基底の場合は第1引数が `[]` で、計算するだけで示せる。帰納の場合は第1引数が `x ∷ xs` で、帰納法の仮定と連結の結合律から従う。帰納法の仮定を使うとき、第2引数は実際には**大きく**なるが、帰納法の対象となる引数が**小さく**なるので問題ない。

再帰や帰納法の対象となる引数が小さくなるにつれて大きくなる補助引数を導入し、一般化するのはよく使われる手だ。ここぞというときに問題を射止められるよう、矢筒にこの一本を入れておこう。

こうして一般化した `shunt` を定義しておけば、再び特殊化して反転をより効率よく実装するのは簡単だ。

```agda
reverse′ : ∀ {A : Set} → List A → List A
reverse′ xs = shunt xs []
```

先ほどの補題を使えば、二つの定義が同等であることをすぐに示せる。

```agda
reverses : ∀ {A : Set} (xs : List A)
  → reverse′ xs ≡ reverse xs
reverses xs =
  begin
    reverse′ xs
  ≡⟨⟩
    shunt xs []
  ≡⟨ shunt-reverse xs [] ⟩
    reverse xs ++ []
  ≡⟨ ++-identityʳ (reverse xs) ⟩
    reverse xs
  ∎
```

リスト `[ 0 , 1 , 2 ]` を高速に反転する例を見てみよう。

```agda
_ : reverse′ [ 0 , 1 , 2 ] ≡ [ 2 , 1 , 0 ]
_ =
  begin
    reverse′ (0 ∷ 1 ∷ 2 ∷ [])
  ≡⟨⟩
    shunt (0 ∷ 1 ∷ 2 ∷ []) []
  ≡⟨⟩
    shunt (1 ∷ 2 ∷ []) (0 ∷ [])
  ≡⟨⟩
    shunt (2 ∷ []) (1 ∷ 0 ∷ [])
  ≡⟨⟩
    shunt [] (2 ∷ 1 ∷ 0 ∷ [])
  ≡⟨⟩
    2 ∷ 1 ∷ 0 ∷ []
  ∎
```

これで反転にかかる時間はリストの長さに比例するようになった。

# 各要素への関数の適用 {#Map}

`map` はリストの各要素に関数を適用し、その結果を並べたリストを作る。`map` は**高階関数**の一例である。高階関数とは、関数を引数として受け取るか、結果として関数を返す関数のことだ。

```agda
map : ∀ {A B : Set} → (A → B) → List A → List B
map f []        =  []
map f (x ∷ xs)  =  f x ∷ map f xs
```

空リストに `map` を適用すると空リストになる。空でないリストに `map` を適用すると、結果の頭部は元のリストの頭部に指定の関数を適用したものになり、尾部は元のリストの尾部に同じ関数で `map` を適用したものになる。

`map` を使ってリストの各要素を 1 ずつ増やす例を見てみよう。

```agda
_ : map suc [ 0 , 1 , 2 ] ≡ [ 1 , 2 , 3 ]
_ =
  begin
    map suc (0 ∷ 1 ∷ 2 ∷ [])
  ≡⟨⟩
    suc 0 ∷ map suc (1 ∷ 2 ∷ [])
  ≡⟨⟩
    suc 0 ∷ suc 1 ∷ map suc (2 ∷ [])
  ≡⟨⟩
    suc 0 ∷ suc 1 ∷ suc 2 ∷ map suc []
  ≡⟨⟩
    suc 0 ∷ suc 1 ∷ suc 2 ∷ []
  ≡⟨⟩
    1 ∷ 2 ∷ 3 ∷ []
  ∎
```

`map` にかかる時間はリストの長さに比例する。

カリー化を利用して、まず `map` を関数に適用して新しい関数を作り、後でその関数を使うと便利なことが多い。

```agda
sucs : List ℕ → List ℕ
sucs = map suc

_ : sucs [ 0 , 1 , 2 ] ≡ [ 1 , 2 , 3 ]
_ =
  begin
    sucs [ 0 , 1 , 2 ]
  ≡⟨⟩
    map suc [ 0 , 1 , 2 ]
  ≡⟨⟩
    [ 1 , 2 , 3 ]
  ∎
```

リストのように、別の型をパラメータとする型には、対応する `map` があることが多い。この `map` は関数を一つ受け取り、その関数の定義域をパラメータとする型から、終域をパラメータとする型への関数を返す。同様に、*n* 個の型をパラメータとする型には、*n* 個の関数をパラメータとする `map` があることが多い。


## 演習 `map-compose`（練習）

合成関数に `map` を適用した結果が、各関数に `map` を適用してから合成した結果と等しいことを証明せよ。

    map (g ∘ f) ≡ map g ∘ map f

証明の最後のステップには外延性が必要になる。

```agda
-- Your code goes here
```

## 演習 `map-++-distribute`（練習）

`map` と連結の間に次の関係があることを証明せよ。

    map f (xs ++ ys) ≡ map f xs ++ map f ys

```agda
-- Your code goes here
```

## 演習 `map-Tree`（練習）

葉に `A` 型の値、内部節点に `B` 型の値を持つ木の型を定義する。

```agda
data Tree (A B : Set) : Set where
  leaf : A → Tree A B
  node : Tree A B → B → Tree A B → Tree A B
```

木に対する適切な `map` 演算子を定義せよ。

    map-Tree : ∀ {A B C D : Set} → (A → C) → (B → D) → Tree A B → Tree C D

```agda
-- Your code goes here
```

# 畳み込み {#Fold}

畳み込み（fold）は演算子と値を受け取り、その演算子でリストの要素を順に組み合わせる。空リストに対する結果には、与えられた値を使う。

```agda
foldr : ∀ {A B : Set} → (A → B → B) → B → List A → B
foldr _⊗_ e []        =  e
foldr _⊗_ e (x ∷ xs)  =  x ⊗ foldr _⊗_ e xs
```

空リストを畳み込むと、与えられた値が得られる。空でないリストを畳み込むには、リストの頭部と、尾部を畳み込んだ結果とを、演算子で組み合わせる。

畳み込みを使ってリストの要素の和を求める例を見てみよう。

```agda
_ : foldr _+_ 0 [ 1 , 2 , 3 , 4 ] ≡ 10
_ =
  begin
    foldr _+_ 0 (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
  ≡⟨⟩
    1 + foldr _+_ 0 (2 ∷ 3 ∷ 4 ∷ [])
  ≡⟨⟩
    1 + (2 + foldr _+_ 0 (3 ∷ 4 ∷ []))
  ≡⟨⟩
    1 + (2 + (3 + foldr _+_ 0 (4 ∷ [])))
  ≡⟨⟩
    1 + (2 + (3 + (4 + foldr _+_ 0 [])))
  ≡⟨⟩
    1 + (2 + (3 + (4 + 0)))
  ∎
```

ここでは `foldr` の `A` と `B` がどちらも `ℕ` になっている。畳み込みにかかる時間はリストの長さに比例する。

カリー化を利用して、まず畳み込みを演算子と値に適用して新しい関数を作り、後でその関数を使うと便利なことが多い。

```agda
sum : List ℕ → ℕ
sum = foldr _+_ 0

_ : sum [ 1 , 2 , 3 , 4 ] ≡ 10
_ =
  begin
    sum [ 1 , 2 , 3 , 4 ]
  ≡⟨⟩
    foldr _+_ 0 [ 1 , 2 , 3 , 4 ]
  ≡⟨⟩
    10
  ∎
```

リスト型に `[]` と `_∷_` の二つの構成子があるのに対応して、畳み込み関数は（リストの引数に加えて）`e` と `_⊗_` の二つの引数を取る。一般に、*n* 個の構成子を持つデータ型には、*n* 個の引数を取る畳み込み関数が対応する。

別の例として、次の等式に注目しよう。

    foldr _∷_ [] xs ≡ xs

ここで `xs` の型を `List A` とすると、`foldr` の `A` は `A` のままで、`B` は `List A` になっている。ここから次の等式が従う。

    xs ++ ys ≡ foldr _∷_ ys xs

この二つの等式の証明は演習に残しておく。


## 演習 `product`（推奨）

畳み込みを使って、数のリストの要素の積を求める関数を定義せよ。例えば、次のようになる。

    product [ 1 , 2 , 3 , 4 ] ≡ 24

```agda
-- Your code goes here
```

## 演習 `foldr-++`（推奨）

畳み込みと連結の間に次の関係があることを示せ。

```agda
postulate
  foldr-++ : ∀ {A B : Set} (_⊗_ : A → B → B) (e : B) (xs ys : List A) →
    foldr _⊗_ e (xs ++ ys) ≡ foldr _⊗_ (foldr _⊗_ e ys) xs
```

```agda
-- Your code goes here
```

## 演習 `foldr-∷`（練習）

次の等式を示せ。

    foldr _∷_ [] xs ≡ xs

さらに、上の `foldr-++` から次の等式が従うことを示せ。

    xs ++ ys ≡ foldr _∷_ ys xs


```agda
-- Your code goes here
```

## 演習 `map-is-foldr`（練習）

畳み込みを使って `map` を定義できることを示せ。

    map f ≡ foldr (λ x xs → f x ∷ xs) []

証明には外延性が必要になる。

```agda
-- Your code goes here
```

## 演習 `fold-Tree`（練習）

先ほどの木の型に対して、適切な畳み込み関数を定義せよ。

    fold-Tree : ∀ {A B C : Set} → (A → C) → (C → B → C → C) → Tree A B → C


```agda
-- Your code goes here
```

## 演習 `map-is-fold-Tree`（練習）

木の型について、`map-is-foldr` に相当する性質を示せ。

```agda
-- Your code goes here
```

## 演習 `sum-downFrom`（発展）

次のように数を降順に並べる関数を定義する。

```agda
downFrom : ℕ → List ℕ
downFrom zero     =  []
downFrom (suc n)  =  n ∷ downFrom n
```

例えば、次のようになる。

```agda
_ : downFrom 3 ≡ [ 2 , 1 , 0 ]
_ = refl
```

数の和 `(n - 1) + ⋯ + 0` が `n * (n ∸ 1) / 2` に等しいことを証明せよ。

    sum (downFrom n) * 2 ≡ n * (n ∸ 1)

```agda
-- Your code goes here
```

# モノイド

畳み込みで使う演算子はふつう結合律を満たし、与える値はその演算子の左単位元でも右単位元でもある。このとき演算子と値は**モノイド**をなす。

モノイドは次のようなレコード型を使って定義できる。

```agda
record IsMonoid {A : Set} (_⊗_ : A → A → A) (e : A) : Set where
  field
    assoc : ∀ (x y z : A) → (x ⊗ y) ⊗ z ≡ x ⊗ (y ⊗ z)
    identityˡ : ∀ (x : A) → e ⊗ x ≡ x
    identityʳ : ∀ (x : A) → x ⊗ e ≡ x

open IsMonoid
```

例えば、加算とゼロ、乗算と 1、連結と空リストはいずれもモノイドをなす。

```agda
+-monoid : IsMonoid _+_ 0
+-monoid =
  record
    { assoc = +-assoc
    ; identityˡ = +-identityˡ
    ; identityʳ = +-identityʳ
    }

*-monoid : IsMonoid _*_ 1
*-monoid =
  record
    { assoc = *-assoc
    ; identityˡ = *-identityˡ
    ; identityʳ = *-identityʳ
    }

++-monoid : ∀ {A : Set} → IsMonoid {List A} _++_ []
++-monoid =
  record
    { assoc = ++-assoc
    ; identityˡ = ++-identityˡ
    ; identityʳ = ++-identityʳ
    }
```

`_⊗_` と `e` がモノイドをなすなら、同じ演算子と任意の値を使った畳み込みを次のように書き換えられる。

```agda
foldr-monoid : ∀ {A : Set} (_⊗_ : A → A → A) (e : A) → IsMonoid _⊗_ e →
  ∀ (xs : List A) (y : A) → foldr _⊗_ y xs ≡ foldr _⊗_ e xs ⊗ y
foldr-monoid _⊗_ e ⊗-monoid [] y =
  begin
    foldr _⊗_ y []
  ≡⟨⟩
    y
  ≡⟨ sym (identityˡ ⊗-monoid y) ⟩
    (e ⊗ y)
  ≡⟨⟩
    foldr _⊗_ e [] ⊗ y
  ∎
foldr-monoid _⊗_ e ⊗-monoid (x ∷ xs) y =
  begin
    foldr _⊗_ y (x ∷ xs)
  ≡⟨⟩
    x ⊗ (foldr _⊗_ y xs)
  ≡⟨ cong (x ⊗_) (foldr-monoid _⊗_ e ⊗-monoid xs y) ⟩
    x ⊗ (foldr _⊗_ e xs ⊗ y)
  ≡⟨ sym (assoc ⊗-monoid x (foldr _⊗_ e xs) y) ⟩
    (x ⊗ foldr _⊗_ e xs) ⊗ y
  ≡⟨⟩
    foldr _⊗_ e (x ∷ xs) ⊗ y
  ∎
```

先ほどの演習 `foldr-++` では次の等式を示した。

    foldr _⊗_ e (xs ++ ys) ≡ foldr _⊗_ (foldr _⊗_ e ys) xs

この結果から、モノイドでは連結したリストの畳み込みを次のように二つの畳み込みに分解できる。

```agda
foldr-monoid-++ : ∀ {A : Set} (_⊗_ : A → A → A) (e : A) → IsMonoid _⊗_ e →
  ∀ (xs ys : List A) → foldr _⊗_ e (xs ++ ys) ≡ foldr _⊗_ e xs ⊗ foldr _⊗_ e ys
foldr-monoid-++ _⊗_ e monoid-⊗ xs ys =
  begin
    foldr _⊗_ e (xs ++ ys)
  ≡⟨ foldr-++ _⊗_ e xs ys ⟩
    foldr _⊗_ (foldr _⊗_ e ys) xs
  ≡⟨ foldr-monoid _⊗_ e monoid-⊗ xs (foldr _⊗_ e ys) ⟩
    foldr _⊗_ e xs ⊗ foldr _⊗_ e ys
  ∎
```

## 演習 `foldl`（練習）

`foldr` と同様の関数で、演算を右結合から左結合に変えた `foldl` を定義せよ。例えば次のようになる。

    foldr _⊗_ e [ x , y , z ]  =  x ⊗ (y ⊗ (z ⊗ e))
    foldl _⊗_ e [ x , y , z ]  =  ((e ⊗ x) ⊗ y) ⊗ z

```agda
-- Your code goes here
```


## 演習 `foldr-monoid-foldl`（練習）

`_⊗_` と `e` がモノイドをなすなら、`foldr _⊗_ e` と `foldl _⊗_ e` が常に同じ結果を計算することを示せ。

```agda
-- Your code goes here
```


# すべての要素について成り立つ述語 All {#All}

リスト上の述語も定義できる。中でも大切なものが `All` と `Any` だ。

リストのすべての要素が述語 `P` を満たすとき、述語 `All P` が成り立つ。

```agda
data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x : A} {xs : List A} → P x → All P xs → All P (x ∷ xs)
```

この型には二つの構成子があり、対応するリストの構成子の名前を再利用している。一つ目は、空リストのすべての要素について `P` が成り立つことを表す。二つ目は、リストの頭部と尾部のすべての要素について `P` が成り立つなら、リスト全体のすべての要素について `P` が成り立つことを表す。Agda は型を手がかりに、構成子がリストを作っているのか、`All P` が成り立つ証拠を作っているのかを見分ける。

例えば、すべての要素が 2 以下のリストでは `All (_≤ 2)` が成り立つ。任意の `n` について `z≤n` が `zero ≤ n` の証明になることを思い出そう。また、任意の `m` と `n` について、`m≤n` が `m ≤ n` の証明なら `s≤s m≤n` は `suc m ≤ suc n` の証明になる。

```agda
_ : All (_≤ 2) [ 0 , 1 , 2 ]
_ = z≤n ∷ s≤s z≤n ∷ s≤s (s≤s z≤n) ∷ []
```

ここで `_∷_` と `[]` は `All P` の構成子である。`List A` の構成子と区別しよう。三つの項はそれぞれ `0 ≤ 2`、`1 ≤ 2`、`2 ≤ 2` の証明である。

（`All` と `List` が同じ名前の構成子を使うのなら、`[_,_,_]` のようなパターンで `List` 型の値も `All` 型の値も作れるのではないかと思うかもしれない。実際、パターンを宣言した時点で両方の型がスコープに入っていれば作れる。ここでは `List` を `[_,_,_]` より前に定義したが、`All` を定義したのはその後なので、この条件を満たさない。）


# いずれかの要素について成り立つ述語 Any

リストのある要素が述語 `P` を満たすとき、述語 `Any P` が成り立つ。

```agda
data Any {A : Set} (P : A → Set) : List A → Set where
  here  : ∀ {x : A} {xs : List A} → P x → Any P (x ∷ xs)
  there : ∀ {x : A} {xs : List A} → Any P xs → Any P (x ∷ xs)
```

一つ目の構成子はリストの頭部が `P` を満たす証拠を与え、二つ目はリストの尾部のある要素が `P` を満たす証拠を与える。例えば、ある値がリストの要素であることを次のように定義できる。

```agda
infix 4 _∈_ _∉_

_∈_ : ∀ {A : Set} (x : A) (xs : List A) → Set
x ∈ xs = Any (x ≡_) xs

_∉_ : ∀ {A : Set} (x : A) (xs : List A) → Set
x ∉ xs = ¬ (x ∈ xs)
```

例えば、ゼロはリスト `[ 0 , 1 , 0 , 2 ]` の要素である。実は、このことは二通りの方法で示せる。ゼロがこのリストの1番目と3番目の二か所に現れることに対応している。

```agda
_ : 0 ∈ [ 0 , 1 , 0 , 2 ]
_ = here refl

_ : 0 ∈ [ 0 , 1 , 0 , 2 ]
_ = there (there (here refl))
```

さらに、3 はこのリストに含まれないことも示せる。含まれるという証明をどのように作ろうとしても矛盾するからだ。

```agda
not-in : 3 ∉ [ 0 , 1 , 0 , 2 ]
not-in (here ())
not-in (there (here ()))
not-in (there (there (here ())))
not-in (there (there (there (here ()))))
not-in (there (there (there (there ()))))
```

5か所に現れる `()` は、それぞれ `3 ≡ 0`、`3 ≡ 1`、`3 ≡ 0`、`3 ≡ 2`、`3 ∈ []` の証拠がありえないことを示している。

# All と連結

二つのリストを連結したリストのすべての要素についてある述語が成り立つのは、元の両方のリストのすべての要素についてその述語が成り立つとき、かつそのときに限る。

```agda
All-++-⇔ : ∀ {A : Set} {P : A → Set} (xs ys : List A) →
  All P (xs ++ ys) ⇔ (All P xs × All P ys)
All-++-⇔ xs ys =
  record
    { to       =  to xs ys
    ; from     =  from xs ys
    }
  where

  to : ∀ {A : Set} {P : A → Set} (xs ys : List A) →
    All P (xs ++ ys) → (All P xs × All P ys)
  to [] ys Pys = ⟨ [] , Pys ⟩
  to (x ∷ xs) ys (Px ∷ Pxs++ys) with to xs ys Pxs++ys
  ... | ⟨ Pxs , Pys ⟩ = ⟨ Px ∷ Pxs , Pys ⟩

  from : ∀ { A : Set} {P : A → Set} (xs ys : List A) →
    All P xs × All P ys → All P (xs ++ ys)
  from [] ys ⟨ [] , Pys ⟩ = Pys
  from (x ∷ xs) ys ⟨ Px ∷ Pxs , Pys ⟩ =  Px ∷ from xs ys ⟨ Pxs , Pys ⟩
```

## 演習 `Any-++-⇔`（推奨）

`All-++-⇔` と同様の結果を、`All` を `Any` に置き換え、`_×_` も適切に置き換えて証明せよ。その結果を使って、`_∈_` と `_++_` の関係を表す同値性を示せ。

```agda
-- Your code goes here
```

## 演習 `All-++-≃`（発展）

同値性 `All-++-⇔` を同型に拡張できることを示せ。

```agda
-- Your code goes here
```

## 演習 `¬Any⇔All¬`（推奨）

`Any` と `All` について次の形のド・モルガンの法則が成り立つことを示せ。

    (¬_ ∘ Any P) xs ⇔ All (¬_ ∘ P) xs

（[宇宙多相性](Equality.lagda.md#unipoly)の節で述べたように、ここで `_∘_` が任意のレベルに一般化されていることがなぜ重要かわかるだろうか。）

次の同値性も成り立つだろうか。

    (¬_ ∘ All P) xs ⇔ Any (¬_ ∘ P) xs

成り立つなら証明し、成り立たないならその理由を説明せよ。


```agda
-- Your code goes here
```

## 演習 `¬Any≃All¬`（発展）

同値性 `¬Any⇔All¬` を同型に拡張できることを示せ。

```agda
-- Your code goes here
```

## 演習 `All-∀`（練習）

`All P xs` が `∀ x → x ∈ xs → P x` と同型であることを示せ。

```agda
-- You code goes here
```


## 演習 `Any-∃`（練習）

`Any P xs` が `∃[ x ] (x ∈ xs × P x)` と同型であることを示せ。

```agda
-- You code goes here
```


# All の決定可能性

述語をブール値を返す関数と考えると、`All` に相当する関数を簡単に定義できる。与えられた述語がリストのすべての要素に対して真を返すときに真を返す関数だ。

```agda
all : ∀ {A : Set} → (A → Bool) → List A → Bool
all p  =  foldr _∧_ true ∘ map p
```

高階関数 `map` と `foldr` を使うと、この関数をとても短く書ける。

期待どおり、ブール値を決定可能性の証拠に置き換えても、やはり `All` に相当するものがある。まず、述語 `P` を `A → Set` 型の関数と考える立場に戻ろう。これは `A` 型の値 `x` を、`x` について性質が成り立つ証拠の型 `P x` に写す。与えられた `x` に対して `P x` の真偽を決定できる関数があるとき、述語 `P` は**決定可能**であるという。

```agda
Decidable : ∀ {A : Set} → (A → Set) → Set
Decidable {A} P  =  ∀ (x : A) → Dec (P x)
```

すると、述語 `P` が決定可能なら、リストのすべての要素がその述語を満たすかどうかも決定可能である。

```agda
All? : ∀ {A : Set} {P : A → Set} → Decidable P → Decidable (All P)
All? P? []                                 =  yes []
All? P? (x ∷ xs) with P? x   | All? P? xs
...                 | yes Px | yes Pxs     =  yes (Px ∷ Pxs)
...                 | no ¬Px | _           =  no λ{ (Px ∷ Pxs) → ¬Px Px   }
...                 | _      | no ¬Pxs     =  no λ{ (Px ∷ Pxs) → ¬Pxs Pxs }
```

リストが空なら、リストのすべての要素について `P` が成り立つことは自明だ。空でない場合の証明は、決定可能な二つの命題の連言も決定可能だと示したときと同様の構造をしている。ここではリストの頭部と尾部についての証拠を組み合わせるのに、`⟨_,_⟩` の代わりに `_∷_` を使う。


## 演習 `Any?`（発展）

`All` に対応して、リストのすべての要素について述語が成り立つかどうかを判定する `all` と `All?` がある。同様に、`Any` にも、リストのある要素について述語が成り立つかどうかを判定する `any` と `Any?` が対応する。これらを定義せよ。

```agda
-- Your code goes here
```


## 演習 `split`（発展）

二つのリストを併合して三つ目のリストが得られるとき、関係 `merge` が成り立つ。

```agda
data merge {A : Set} : (xs ys zs : List A) → Set where

  [] :
      --------------
      merge [] [] []

  left-∷ : ∀ {x xs ys zs}
    → merge xs ys zs
      --------------------------
    → merge (x ∷ xs) ys (x ∷ zs)

  right-∷ : ∀ {y xs ys zs}
    → merge xs ys zs
      --------------------------
    → merge xs (y ∷ ys) (y ∷ zs)
```

例えば、次のようになる。

```agda
_ : merge [ 1 , 4 ] [ 2 , 3 ] [ 1 , 2 , 3 , 4 ]
_ = left-∷ (right-∷ (right-∷ (left-∷ [])))

```

決定可能な述語とリストが与えられたとき、そのリストを、併合すると元のリストになる二つのリストに分割できる。一方のリストの要素はすべて述語を満たし、もう一方のリストの要素はどれも述語を満たさない。

通常のリスト関数 `filter` の変種として、次の関数を定義せよ。決定可能な述語とリストを受け取り、その述語を満たす要素のリストと満たさない要素のリストを、それぞれに対応する証明とともに返す関数である。

    split : ∀ {A : Set} {P : A → Set} (P? : Decidable P) (zs : List A)
      → ∃[ xs ] ∃[ ys ] ( merge xs ys zs × All P xs × All (¬_ ∘ P) ys )

```agda
-- Your code goes here
```

# 標準ライブラリ

この章で扱ったものと同様の定義は標準ライブラリにもある。

```agda
import Data.List using (List; _++_; length; reverse; map; foldr; downFrom)
import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Membership.Propositional using (_∈_)
import Data.List.Properties
  using (reverse-++-commute; map-compose; map-++-commute; foldr-++; map-is-foldr)
import Algebra.Structures using (IsMonoid)
import Relation.Unary using (Decidable)
import Relation.Binary using (Decidable)
```

標準ライブラリの `IsMonoid` は、同値関係もパラメータに取るという点で、この章の定義と異なる。

`Relation.Unary` と `Relation.Binary` はそれぞれ `Decidable` を定義している。前者は単項関係用で、この章の `P` のように単項述語を扱うときに使う。後者は二項関係用で、以前に扱った `_≤_` のような二項関係に使う。

# Unicode

この章では次の Unicode 文字を使う。

    ∷  U+2237  PROPORTION  (\::)
    ⊗  U+2297  CIRCLED TIMES  (\otimes, \ox)
    ∈  U+2208  ELEMENT OF  (\in)
    ∉  U+2209  NOT AN ELEMENT OF  (\inn, \notin)
