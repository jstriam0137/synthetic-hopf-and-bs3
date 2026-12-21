{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthTenChart where

-- With the suspended summand gone, the kernel generator itself
-- gives the integral coordinates on π₂₂(S¹⁰).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective; GroupEquiv; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; compGroupHom)
open import LowProducts using (ν)
open import ElevenHighKernel using (module Ten)
open import TwelfthTen using (module TenKernel; module Decomposition; module EvenImage)
open import TwelfthUpper using (module Diagram)
open Diagram using (A₁₀; E₉; E₁₀)
open TenKernel using (hom)
open IsGroupHom
import TwelfthIntegral

private
  module A = GroupStr (snd A₁₀)
  e = fst Decomposition.from-nine
  abstract
    first : (x : fst (ℤGroup/ 12)) → fst e (x , 1π' 21) ≡ fst hom x
    first x = cong (fst hom x A.·_) (pres1 (snd E₉)) ∙ A.·IdR _

    injective : isInjective hom
    injective x p = cong fst (isoFunInjective (equivToIso e) (x , 1π' 21) ((0 , tt) , 1π' 21)
      (first x ∙ p ∙ sym (pres1 (snd Decomposition.from-nine))))

abstract
  zero : (x : fst A₁₀) → isInKer E₁₀ x
  zero x = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst (compGroupHom E₉ E₁₀)) (isContr→isProp TwelfthIntegral.nine v (1π' 21))
    ∙ pres1 (snd (compGroupHom E₉ E₁₀)) }) (EvenImage.descend x)

ten : GroupEquiv (ℤGroup/ 12) A₁₀
ten = BijectionIsoToGroupEquiv (bijIso hom injective (λ x → transport (TenKernel.kernel x) (zero x)))

at-one : fst (fst ten) (1 , tt) ≡ ∣ Ten.W.w ∘∙ ν 14 ∣₂
at-one = TenKernel.at-one
