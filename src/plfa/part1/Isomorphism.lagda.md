---
title     : "Isomorphism: 同型と埋め込み"
permalink : /Isomorphism/
---

```agda
module plfa.part1.Isomorphism where
```

この節では、二つの型が等しいことを表す手段として同型を、一方の型が他方の型より小さいことを表す手段として埋め込みを導入する。次の章では同型を使って、積や和といった型の演算が結合律、交換律、分配律に似た性質を満たすことを示す。

# インポート

```agda
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; cong-app)
open Eq.≡-Reasoning
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-comm)
```


# ラムダ式

まず、この章でもほかの章でも役に立ついくつかの準備をしておこう。ラムダ式、関数合成、外延性の三つだ。

**ラムダ式**（lambda expression）を使うと、関数に名前を付けずに簡潔に定義できる。次の形の項は、

    λ{ P₁ → N₁; ⋯ ; Pₙ → Nₙ }

以下の等式で定義される関数 `f` と同等である。

    f P₁ = N₁
    ⋯
    f Pₙ = Nₙ

ここで各 `Pₙ` はパターン（等式の左辺）、各 `Nₙ` は式（等式の右辺）だ。

等式が一つしかなく、パターンが変数である場合には、次の記法も使える。

    λ x → N

または、

    λ (x : A) → N

どちらも `λ{x → N}` と同等だ。後者では関数の定義域を指定できる。

名前の付いた関数よりも無名のラムダ式のほうが便利なことが多い。長い型宣言を書かずに済むし、ちょうど関数を使うところに定義が現れるので、書き手は前もって宣言しておくことを覚えておかなくてよいし、読み手はコードの中から定義を探さずに済む。


# 関数合成

以下では関数合成を使う。

```agda
_∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → (A → C)
(g ∘ f) x  = g (f x)
```

すなわち `g ∘ f` は、まず `f` を適用し、次に `g` を適用する関数だ。ラムダ式を使って、同等の定義を次のように書ける。

```agda
_∘′_ : ∀ {A B C : Set} → (B → C) → (A → B) → (A → C)
g ∘′ f  =  λ x → g (f x)
```


<a id="extensionality"></a>

# 外延性 {#extensionality}

外延性とは、関数を区別する唯一の方法はそれを適用してみることだという主張である。二つの関数を同じ引数に適用したときに常に同じ結果が得られるなら、両者は同じ関数だ。これは[先ほど](Equality.lagda.md#cong)導入した `cong-app` の逆にあたる。

Agda は外延性を前提にしていないが、次のように公理として仮定できる。

```agda
postulate
  extensionality : ∀ {A B : Set} {f g : A → B}
    → (∀ (x : A) → f x ≡ g x)
      -----------------------
    → f ≡ g
```

外延性は Agda の基礎をなす理論と矛盾しないことがわかっているので、公理として仮定しても問題は生じない。

たとえば、二つのライブラリの結果を両方とも使いたいとしよう。一方では[自然数の章](Naturals.lagda.md)と同じように加法が定義されているが、もう一方では引数の役割が逆になっている。

```agda
_+′_ : ℕ → ℕ → ℕ
m +′ zero  = m
m +′ suc n = suc (m +′ n)
```

交換律を使うと、どちらの演算子も同じ引数を与えれば常に同じ結果を返すことを簡単に示せる。

```agda
same-app : ∀ (m n : ℕ) → m +′ n ≡ m + n
same-app m n rewrite +-comm m n = helper m n
  where
  helper : ∀ (m n : ℕ) → m +′ n ≡ n + m
  helper m zero    = refl
  helper m (suc n) = cong suc (helper m n)
```

しかし、この二つの演算子は実際に区別できないと主張できると便利なことがある。外延性を二度適用すれば、そう主張できる。

```agda
same : _+′_ ≡ _+_
same = extensionality (λ m → extensionality (λ n → same-app m n))
```

この先でも、ときどき外延性を公理として仮定する必要がある。

もっと一般に、依存関数について外延性を仮定したいこともある。

```agda
postulate
  ∀-extensionality : ∀ {A : Set} {B : A → Set} {f g : ∀(x : A) → B x}
    → (∀ (x : A) → f x ≡ g x)
      -----------------------
    → f ≡ g
```

ここでは `f` と `g` の型が `A → B` から `∀ (x : A) → B x` に変わり、通常の関数から依存関数に一般化されている。


# 同型

二つの集合の間に一対一の対応があるとき、それらの集合は同型であるという。同型を形式的に定義すると、次のようになる。

```agda
infix 0 _≃_
record _≃_ (A B : Set) : Set where
  field
    to   : A → B
    from : B → A
    from∘to : ∀ (x : A) → from (to x) ≡ x
    to∘from : ∀ (y : B) → to (from y) ≡ y
open _≃_
```

定義を詳しく見てみよう。集合 `A` と `B` の間の同型は、次の四つからなる。

  1. `A` から `B` への関数 `to`
  2. `B` から `A` に戻る関数 `from`
  3. `from` が `to` の**左逆関数**であることの証拠 `from∘to`
  4. `from` が `to` の**右逆関数**であることの証拠 `to∘from`

具体的には、三つ目は `from ∘ to` が恒等関数であることを、四つ目は `to ∘ from` が恒等関数であることを主張している。名前はそこから取った。`open _≃_` と宣言することで、`to`、`from`、`from∘to`、`to∘from` という名前が使えるようになる。この宣言がないと、`_≃_.to` などと書かなくてはならない。

ここで初めてレコードを使った。レコード宣言は、次のような構成子を一つだけ持つデータ型の宣言とよく似た働きをする。（細かな違いについては[論理結合子の章](Connectives.lagda.md)で説明する。）

```agda
data _≃′_ (A B : Set): Set where
  mk-≃′ : ∀ (to : A → B) →
          ∀ (from : B → A) →
          ∀ (from∘to : (∀ (x : A) → from (to x) ≡ x)) →
          ∀ (to∘from : (∀ (y : B) → to (from y) ≡ y)) →
          A ≃′ B

to′ : ∀ {A B : Set} → (A ≃′ B) → (A → B)
to′ (mk-≃′ f g g∘f f∘g) = f

from′ : ∀ {A B : Set} → (A ≃′ B) → (B → A)
from′ (mk-≃′ f g g∘f f∘g) = g

from∘to′ : ∀ {A B : Set} → (A≃B : A ≃′ B) → (∀ (x : A) → from′ A≃B (to′ A≃B x) ≡ x)
from∘to′ (mk-≃′ f g g∘f f∘g) = g∘f

to∘from′ : ∀ {A B : Set} → (A≃B : A ≃′ B) → (∀ (y : B) → to′ A≃B (from′ A≃B y) ≡ y)
to∘from′ (mk-≃′ f g g∘f f∘g) = f∘g
```

レコード型の値は、次の構文で作る。

    record
      { to    = f
      ; from  = g
      ; from∘to = g∘f
      ; to∘from = f∘g
      }

これは、対応する帰納的データ型の構成子を次のように使うことに相当する。

    mk-≃′ f g g∘f f∘g

ここで `f`、`g`、`g∘f`、`f∘g` はそれぞれ適切な型の値である。


# 同型は同値関係である

同型は同値関係である。すなわち、反射性、対称性、推移性を満たす。同型が反射性を満たすことを示すには、`to` と `from` の両方に恒等関数を使う。

```agda
≃-refl : ∀ {A : Set}
    -----
  → A ≃ A
≃-refl =
  record
    { to      = λ{x → x}
    ; from    = λ{y → y}
    ; from∘to = λ{x → refl}
    ; to∘from = λ{y → refl}
    }
```

ここでは `to` と `from` をどちらも恒等関数に束縛し、`from∘to` と `to∘from` をどちらも引数を捨てて `refl` を返す関数に束縛している。この場合、左逆関数については `from (to x)` が `x` に簡約され、右逆関数についても同様なので、証明は `refl` だけで十分だ。

同型が対称性を満たすことを示すには、`to` と `from` の役割を入れ替え、`from∘to` と `to∘from` の役割も入れ替えればよい。

```agda
≃-sym : ∀ {A B : Set}
  → A ≃ B
    -----
  → B ≃ A
≃-sym A≃B =
  record
    { to      = from A≃B
    ; from    = to   A≃B
    ; from∘to = to∘from A≃B
    ; to∘from = from∘to A≃B
    }
```

同型が推移性を満たすことを示すには、`to` 同士、`from` 同士をそれぞれ合成し、互いに逆関数であることの証明を等式推論で組み合わせる。

```agda
≃-trans : ∀ {A B C : Set}
  → A ≃ B
  → B ≃ C
    -----
  → A ≃ C
≃-trans A≃B B≃C =
  record
    { to       = to   B≃C ∘ to   A≃B
    ; from     = from A≃B ∘ from B≃C
    ; from∘to  = λ{x →
        begin
          (from A≃B ∘ from B≃C) ((to B≃C ∘ to A≃B) x)
        ≡⟨⟩
          from A≃B (from B≃C (to B≃C (to A≃B x)))
        ≡⟨ cong (from A≃B) (from∘to B≃C (to A≃B x)) ⟩
          from A≃B (to A≃B x)
        ≡⟨ from∘to A≃B x ⟩
          x
        ∎}
    ; to∘from = λ{y →
        begin
          (to B≃C ∘ to A≃B) ((from A≃B ∘ from B≃C) y)
        ≡⟨⟩
          to B≃C (to A≃B (from A≃B (from B≃C y)))
        ≡⟨ cong (to B≃C) (to∘from A≃B (from B≃C y)) ⟩
          to B≃C (from B≃C y)
        ≡⟨ to∘from B≃C y ⟩
          y
        ∎}
     }
```


# 同型に対する等式推論

等式推論を同型向けに変えるのは簡単だ。基本的には、先ほどの等しさに対する定義をそのまま同型に写せばよい。自明な同型が出てくることは自明な等式に比べてずっと少ないので、`_≡⟨⟩_` に相当する形式は省く。

```agda
module ≃-Reasoning where

  infix  1 ≃-begin_
  infixr 2 _≃⟨_⟩_
  infix  3 _≃-∎

  ≃-begin_ : ∀ {A B : Set}
    → A ≃ B
      -----
    → A ≃ B
  ≃-begin A≃B = A≃B

  _≃⟨_⟩_ : ∀ (A : Set) {B C : Set}
    → A ≃ B
    → B ≃ C
      -----
    → A ≃ C
  A ≃⟨ A≃B ⟩ B≃C = ≃-trans A≃B B≃C

  _≃-∎ : ∀ (A : Set)
      -----
    → A ≃ A
  A ≃-∎ = ≃-refl

open ≃-Reasoning
```


# 埋め込み

同型の条件を弱めた**埋め込み**（embedding）という概念も必要になる。同型は二つの型が一対一に対応することを示す。埋め込みは、第1の型が第2の型に含まれること、あるいは、これと同じことだが、第2の型から第1の型への多対一の対応があることを示す。

埋め込みを形式的に定義すると次のようになる。

```agda
infix 0 _≲_
record _≲_ (A B : Set) : Set where
  field
    to      : A → B
    from    : B → A
    from∘to : ∀ (x : A) → from (to x) ≡ x
open _≲_
```

`to∘from` フィールドがないことを除けば、同型と同じだ。したがって、`from` が `to` の左逆関数であることはわかるが、右逆関数でもあるかどうかはわからない。

埋め込みは反射性と推移性を満たすが、対称性は満たさない。証明は同型についての同様の証明を短くしたものだ。

```agda
≲-refl : ∀ {A : Set} → A ≲ A
≲-refl =
  record
    { to      = λ{x → x}
    ; from    = λ{y → y}
    ; from∘to = λ{x → refl}
    }

≲-trans : ∀ {A B C : Set} → A ≲ B → B ≲ C → A ≲ C
≲-trans A≲B B≲C =
  record
    { to      = λ{x → to   B≲C (to   A≲B x)}
    ; from    = λ{y → from A≲B (from B≲C y)}
    ; from∘to = λ{x →
        begin
          from A≲B (from B≲C (to B≲C (to A≲B x)))
        ≡⟨ cong (from A≲B) (from∘to B≲C (to A≲B x)) ⟩
          from A≲B (to A≲B x)
        ≡⟨ from∘to A≲B x ⟩
          x
        ∎}
     }
```

二つの型が互いに相手の型に埋め込めて、しかも埋め込みに使う関数が対応していれば、両者が同型であることも簡単にわかる。これは反対称性の弱い形である。

```agda
≲-antisym : ∀ {A B : Set}
  → (A≲B : A ≲ B)
  → (B≲A : B ≲ A)
  → (to A≲B ≡ from B≲A)
  → (from A≲B ≡ to B≲A)
    -------------------
  → A ≃ B
≲-antisym A≲B B≲A to≡from from≡to =
  record
    { to      = to A≲B
    ; from    = from A≲B
    ; from∘to = from∘to A≲B
    ; to∘from = λ{y →
        begin
          to A≲B (from A≲B y)
        ≡⟨ cong (to A≲B) (cong-app from≡to y) ⟩
          to A≲B (to B≲A y)
        ≡⟨ cong-app to≡from (to B≲A y) ⟩
          from B≲A (to B≲A y)
        ≡⟨ from∘to B≲A y ⟩
          y
        ∎}
    }
```

最初の三つの成分は埋め込みからそのまま写している。最後の成分では、`B ≲ A` の左逆関数の性質と、二つの埋め込みの `to` と `from` どうしの等しさを組み合わせ、同型に必要な右逆関数の性質を導いている。

# 埋め込みに対する等式推論

同型に使ったのと同様に、埋め込みについても式を縦に並べた推論ができるようにしておこう。

```agda
module ≲-Reasoning where

  infix  1 ≲-begin_
  infixr 2 _≲⟨_⟩_
  infix  3 _≲-∎

  ≲-begin_ : ∀ {A B : Set}
    → A ≲ B
      -----
    → A ≲ B
  ≲-begin A≲B = A≲B

  _≲⟨_⟩_ : ∀ (A : Set) {B C : Set}
    → A ≲ B
    → B ≲ C
      -----
    → A ≲ C
  A ≲⟨ A≲B ⟩ B≲C = ≲-trans A≲B B≲C

  _≲-∎ : ∀ (A : Set)
      -----
    → A ≲ A
  A ≲-∎ = ≲-refl

open ≲-Reasoning
```

## 演習 `≃-implies-≲`（練習）

どんな同型からも埋め込みが得られることを示そう。

```agda
postulate
  ≃-implies-≲ : ∀ {A B : Set}
    → A ≃ B
      -----
    → A ≲ B
```

```agda
-- Your code goes here
```

<a id="iff"></a>

## 演習 `_⇔_`（練習） {#iff}

命題の同値（「〜であるとき、かつそのときに限る」ともいう）を次のように定義する。

```agda
record _⇔_ (A B : Set) : Set where
  field
    to   : A → B
    from : B → A
```

同値が反射性、対称性、推移性を満たすことを示そう。

```agda
-- Your code goes here
```

## 演習 `Bin-embedding`（発展） {#Bin-embedding}

演習 [Bin](Naturals.lagda.md#Bin) と [Bin-laws](Induction.lagda.md#Bin-laws) を思い出そう。そこでは、自然数を表すビット列のデータ型 `Bin` を定義し、次の関数と述語を定義するよう求めた。

    to : ℕ → Bin
    from : Bin → ℕ

これらは次の性質を満たす。

    from (to n) ≡ n

以上を使って、`ℕ` から `Bin` への埋め込みがあることを示そう。

```agda
-- Your code goes here
```

`to` と `from` が同型をなさないのはなぜだろうか。

# 標準ライブラリ

この章の定義とよく似たものが標準ライブラリにある。

```agda
import Function.Base using (_∘_)
import Function.Bundles using (_↔_; _↩_)
```

標準ライブラリの `_↔_` と `_↩_` は、それぞれここでの `_≃_` と `_≲_` に対応する。ただし標準ライブラリのものは、入れ子になったレコード構造に依存し、任意の同値関係をパラメータに取るため、やや使いにくい。

# Unicode

この章では次の Unicode 文字を使う。

    ∘  U+2218  RING OPERATOR (\o, \circ, \comp)
    λ  U+03BB  GREEK SMALL LETTER LAMBDA (\lambda, \Gl)
    ≃  U+2243  ASYMPTOTICALLY EQUAL TO (\~-)
    ≲  U+2272  LESS-THAN OR EQUIVALENT TO (\<~)
    ⇔  U+21D4  LEFT RIGHT DOUBLE ARROW (\<=>)
