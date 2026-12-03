{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.DetectedSecondarySquare where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base

record Square {S T U V : AbGroup ℓ-zero} (d : AbGroupHom S T) (e : AbGroupHom U V) : Type₀ where
  field
    source : AbGroupHom S U
    target : AbGroupHom T V
    commutes : (x : S .fst) → target .fst (d .fst x) ≡ e .fst (source .fst x)
    point : S .fst
    detects : source .fst point ≡ AbGroupStr.0g (U .snd) → ⊥
