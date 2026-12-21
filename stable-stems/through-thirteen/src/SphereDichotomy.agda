{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereDichotomy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Truncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isSurjective; isInjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv; GroupIso→GroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
import CyclicSphereTest
open IsGroupHom

module At (n : ℕ) where
  S = S₊∙ (suc n)
  K = T.hLevelTrunc∙ (suc n + 2) S
  s : S →∙ K
  s = T.∣_∣ₕ , refl
  private
    abstract
      coord : GroupEquiv (π'Gr n K) ℤGroup
      coord = compGroupEquiv (invGroupEquiv (BijectionIsoToGroupEquiv
        (bijIso (π'∘∙Hom n s) (post-injective n s (truncation-unit-connected (suc n + 2)))
          (post-surjective n s (isConnectedFunSubtr (suc n + 1) 1 _
            (subst (λ m → Cubical.Homotopy.Connected.isConnectedFun m (fst s))
              (+-suc (suc n) 1) (truncation-unit-connected (suc n + 2))))))))
        (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))

  module Read {X : Pointed₀} (q : X →∙ K) (detect : isInjective (π'∘∙Hom n q)) where
    h = compGroupHom (π'∘∙Hom n q) (GroupEquiv→GroupHom coord)
    abstract
      detects : isInjective h
      detects x p = detect x (sym (retEq (fst coord) (fst (π'∘∙Hom n q) x))
        ∙ cong (invEq (fst coord)) (p ∙ sym (pres1 (snd coord))) ∙ retEq (fst coord) _)

      dichotomy : (w : S →∙ X) → isSurjective (π'∘∙Hom n w) →
        isContr (π' (suc n) X) ⊎ isInjective (π'∘∙Hom n w)
      dichotomy w onto = CyclicSphereTest.Test.dichotomy ∣ idfun∙ S ∣₂
        (πₙ'Sⁿ-gen-by-idfun n) (π'∘∙Hom n w) onto h detects
