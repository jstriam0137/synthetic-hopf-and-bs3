{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorIncidentQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import HopfInvariantOne.Geometry.SmashExteriorArmMap as Arm
import HopfInvariantOne.Geometry.StaircaseOuterIncident as Actual

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  m = suc (n + j)
  module A = Actual.At F G f g n i j using (module S; module V; φ; factor)
  open Arm.At F G f g n i j public using (factor; one-arm)

  projected : (x : typ A.V.L.L) →
    A.S.layer-projection (suc n) i j (left tt) .fst (inr (A.V.L.inclusion .fst x))
      ≡ factor .fst (A.V.collapse x)
  projected x = A.factor x ∙ one-arm (A.V.collapse x)
