{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SphereMapThom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.Functions.Fibration using (totalEquiv)
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Sn.Base
open import Cubical.Relation.Nullary using (¬_)
open import HopfResearch.SphericalThom using (Classes; module SphereFamily)

-- At a single point, the map must have the specified homotopy fibre.
-- The total space of its homotopy fibres recovers the original domain.
module ForMap (k m : ℕ) (different : ¬ (suc k ≡ m))
  (f : S₊ (suc m) → S₊ (suc (suc k)))
  (b : S₊ (suc (suc k))) (chart : fiber f b ≃ S₊ (suc k)) where

  private
    graph = totalEquiv f
    total = invEquiv graph
    module Thom = SphereFamily k m different b (fiber f) chart total

    triangle : Thom.projection ≡ f
    triangle = funExt λ x → cong fst
      (cong (invEq total) (sym (retEq graph x)) ∙ retEq total (graph .fst x))

  classes : Classes (suc (suc k)) (Pushout (λ _ → tt) f)
  classes = subst (λ g → Classes (suc (suc k)) (Pushout (λ _ → tt) g))
    triangle Thom.classes
