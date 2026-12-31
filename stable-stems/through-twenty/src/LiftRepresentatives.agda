{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LiftRepresentatives where

-- A lift in a homotopy group gives a pointed square, keeping
-- the chosen class on the upper side. Both choices stay under ∥_∥₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import SteenrodChains using (Profile)
open import AdamsStage using (Spots)
open import BinaryTowerLES using (module Observation)
import TowerPrecomposition

module Along (k : ℕ) {Y X : Pointed₀} (p : Y →∙ X) (f : S₊∙ (suc k) →∙ X) where
  LiftSquare = Σ[ v ∈ (S₊∙ (suc k) →∙ Y) ] p ∘∙ v ≡ f
  abstract
    realize : (x : π' (suc k) Y) → fst (π'∘∙Hom k p) x ≡ ST.∣ f ∣₂ →
      T.∥ Σ[ s ∈ LiftSquare ] ST.∣ fst s ∣₂ ≡ x ∥₁
    realize = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ v e →
      T.map (λ h → (v , h) , refl) (Iso.fun ST.PathIdTrunc₀Iso e)

module Step (i j : ℕ) (μ : S₊∙ (suc j) →∙ S₊∙ (suc i)) (neq : ¬ (suc i ≡ suc j))
  (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
  module A = Observation P b X o
  module U = TowerPrecomposition.At.Layer i j μ P b X o
  abstract
    lifts : (u : S₊∙ (suc i) →∙ X) → T.∥ Along.LiftSquare j A.S.projection (u ∘∙ μ) ∥₁
    lifts u = T.rec T.squash₁ (λ { (v , e) →
      T.map fst (Along.realize j A.S.projection (u ∘∙ μ) v e) }) (U.extra neq ST.∣ u ∣₂)
