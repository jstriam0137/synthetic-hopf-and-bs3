{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryCoordinate where

-- An individual coordinate kills the image of the next stage
-- and all doubles, even if its degree occurs more than once.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import BinaryTowerLES using (V; module Observation; module Op)
open import ObservationExact using (module At)
open import SteenrodChains using (Profile)
open import AdamsStage using (Spots)

module On (k : ℕ) (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X)
  (z : X →∙ EM∙ ℤ/2 (suc k)) (h : z ∘∙ Observation.S.projection P b X o ≡ const∙ _ _) where
  module A = Observation P b X o
  module D = At P b X o
  p = A.proj k
  r = π'∘∙Hom k z

  abstract
    next : (x : π' (suc k) A.Y) → isInKer r (fst p x)
    next = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (sym (∘∙-assoc z A.S.projection u) ∙ cong (_∘∙ u) h
        ∙ →∙Homogeneous≡ (isHomogeneousEM _) refl)

module Positive (k : ℕ) (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X)
  (z : X →∙ EM∙ ℤ/2 (suc (suc k))) (h : z ∘∙ Observation.S.projection P b X o ≡ const∙ _ _) where
  open On (suc k) P b X o z h public using (p; r; next; module D)
  abstract
    double : (x : π' (suc (suc k)) X) → isInKer r (Op.twice (V (suc k) X) x)
    double x = T.rec (ST.squash₂ _ _) (λ { (v , e) →
      cong (fst r) (sym e) ∙ next v }) (D.doubled k x)
