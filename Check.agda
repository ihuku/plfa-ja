module Check where

open import Naturals
open import Agda.Builtin.Equality using (_≡_; refl)

{-# BUILTIN NATURAL ℕ #-}

check : seven ≡ 7
check = refl
