{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OmegaFourteen where

-- The zero Whitehead product w₁₃ν₂₅ means every third-stem
-- element is a James value. In particular ν itself occurs.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import LowProducts using (ν)
import ThirteenNuDeath as Death
import JamesInvariant

module James = JamesInvariant.James 11 26 (8 , refl) (7 , refl) using (H; exact-P)
H = James.H

abstract
  onto : isSurjective H
  onto x = James.exact-P x (Death.column x)

  exists : T.∥ Σ[ x ∈ π' 30 (S₊∙ 14) ] fst H x ≡ ST.∣ ν 20 ∣₂ ∥₁
  exists = onto ST.∣ ν 20 ∣₂
