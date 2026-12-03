{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ScalarBasisRead where

-- A Boolean value on each basis vector defines a genuine linear
-- functional on the direct sum over F₂.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as DS

pick : Bool → AbGroupHom AC.Scalars AC.Scalars
pick false = trivGroupHom
pick true = idGroupHom
chosen : (b : Bool) → pick b .fst true ≡ b
chosen false = refl
chosen true = refl

module Construction (I : Type₀) (f : I → Bool) where
  private module S = DS.Construction I (λ _ → AC.Scalars)
  read : AbGroupHom S.Total AC.Scalars
  read = UP.⊕HIT→H-hom I S.Carrier S.structure AC.Scalars (λ i → pick (f i))
  on-basis : (i : I) → read .fst (S.basis i .fst true) ≡ f i
  on-basis i = chosen (f i)
