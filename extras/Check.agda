module Check where

open import plfa.part1.Naturals
open import Agda.Builtin.Equality using (_≡_; refl)

{-# BUILTIN NATURAL ℕ #-}

check : seven ≡ 7
check = refl
