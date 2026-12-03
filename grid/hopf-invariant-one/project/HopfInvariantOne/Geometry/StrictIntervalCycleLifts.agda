{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StrictIntervalCycleLifts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd; ΣPathP)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isInKer)
open import Cubical.Homotopy.Group.Base using (πIso)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.FiniteIntervalCycleLifts as Long

-- The join uses fibers over the images of the two input basepoints.
-- Transport the given long fiber to that convention, retaining the
-- short restriction back to the specified first-page cycle.
module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C)
  (hom : isHomogeneous (fiber∙ f)) (n : ℕ) where
  h = g ∘∙ f
  strict : A →∙ (typ C , h .fst (pt A))
  strict = h .fst , refl
  change : fiber∙ strict ≃∙ fiber∙ h
  change .fst = Σ-cong-equiv-snd (λ _ → compPathrEquiv (h .snd))
  change .snd = ΣPathP (refl , sym (lUnit (h .snd)))
  projection : F.projection h ∘∙ ≃∙map change ≡ F.projection strict
  projection = ΣPathP (refl , sym (rUnit refl))
  private module L = Long.At f g hom n using (δ; res; lifts)
  read = F.pre-fiber g f ∘∙ ≃∙map change
  δ = L.δ
  module On (x : πAb (suc n) (fiber∙ g) .fst) where
    private e = πIso change (suc (suc n)) .fst
    lifts : isInKer δ x → isInIm (πAbMap (suc n) read) x
    lifts killed = PT.map (λ { (v , ε) → invEq e v ,
      (map-compose (suc n) (F.pre-fiber g f) (≃∙map change) (invEq e v)
      ∙ cong (L.res .fst) (secEq e v) ∙ ε) }) (L.lifts x killed)
      where open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose)
