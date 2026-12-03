{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.HomologyFromSingleCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; isoFunInjective)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; makeIsGroupHom)
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.OneDimensionalDetection as Single
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

binary : AbGroupEquiv ℤ/2 AC.Scalars
binary .fst = isoToEquiv (iso bit fin (λ { false → refl ; true → refl }) (ℤ/2-elim refl refl))
  where
  bit : ℤ/2 .fst → Bool
  bit = ℤ/2-elim false true
  fin : Bool → ℤ/2 .fst
  fin false = fzero
  fin true = fone
binary .snd = makeIsGroupHom (ℤ/2-elim (ℤ/2-elim refl refl) (ℤ/2-elim refl refl))

module At (C : HC.ShortComplex ℓ-zero) (f : AbGroupHom (HC.ShortComplex.Middle C) ℤ/2)
  (mono : (x y : HC.ShortComplex.Middle C .fst) → f .fst x ≡ f .fst y → x ≡ y)
  (zero-in : (x : HC.ShortComplex.Incoming C .fst) →
    HC.ShortComplex.incoming C .fst x ≡ AbGroupStr.0g (HC.ShortComplex.Middle C .snd)) where
  private
    module H = HC.Construction C
    back = invGroupEquiv (Single.NoBoundaries.equivalence C zero-in)
    recover = back .fst .fst
  coordinate : AbGroupHom H.Homology ℤ/2
  coordinate .fst x = f .fst (recover x .fst)
  coordinate .snd = makeIsGroupHom λ x y → cong (λ z → f .fst (z .fst)) (IsGroupHom.pres· (back .snd) x y)
    ∙ IsGroupHom.pres· (f .snd) (recover x .fst) (recover y .fst)
  faithful : (x y : H.Homology .fst) → coordinate .fst x ≡ coordinate .fst y → x ≡ y
  faithful x y p = isoFunInjective (equivToIso (back .fst)) x y (H.cycle≡ (mono _ _ p))
