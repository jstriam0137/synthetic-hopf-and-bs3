{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.BinaryImageEquivalence where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

module At {G H : AbGroup ℓ-zero} (f : AbGroupHom G H) (injective : isInjective f)
  (e : AbGroupEquiv AC.Scalars H) (x : G .fst) (generator : f .fst x ≡ e .fst .fst true) where
  private
    fiber : (b : Bool) → isInIm f (e .fst .fst b)
    fiber false = PT.∣ AbGroupStr.0g (G .snd) , IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (e .snd)) ∣₁
    fiber true = PT.∣ x , generator ∣₁
    surjective : isSurjective f
    surjective y = subst (isInIm f) (secEq (e .fst) y) (fiber (invEq (e .fst) y))
  equivalence : AbGroupEquiv G H
  equivalence = BijectionIsoToGroupEquiv (bijIso f injective surjective)
