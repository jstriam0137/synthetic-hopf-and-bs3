{-# OPTIONS --safe --cubical --guardedness #-}
module VanishingClient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
import StableStems.Range as Range
import StableStems.Vanishing as V

fourth : (k : ℕ) → isContr (fst (Range.Stem.G 4 k))
fourth = V.fourth-stem

fifth : (k : ℕ) → isContr (fst (Range.Stem.G 5 k))
fifth = V.fifth-stem
