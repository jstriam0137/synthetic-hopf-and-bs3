{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalRelativeCycleRepresentative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Susp.Base using (Susp∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-constant-zero)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SuspensionEvaluation using (homotopy-suspension)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.LayerDifferentialCompatibility as Layers
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps

module At {A B C : Pointed₀} (h : A →∙ B) (g : B →∙ C) (n : ℕ) where
  private
    module F = PointedArrow h using (Cofiber)
    module G = PointedArrow g using (Cofiber)
    module Z = D.Duality h g using (relative-first-differential; layer-relative-comparison)
    k = 2 + n
    module S = Reps.At {ℓ-zero} k using (A; cl; representative; model; natural)
    W = Susp∙ (typ F.Cofiber)
    δ = Layers.Differential.layer-differential h g
    zero = AbGroupStr.0g
    const-cl : S.cl (const∙ S.A W) ≡ zero (πAb k W .snd)
    const-cl = cong S.cl (sym (∘∙-idˡ (const∙ S.A W)))
      ∙ sym (S.natural (const∙ S.A W) (idfun∙ S.A)) ∙ map-constant-zero k (S.cl (idfun∙ S.A))
  module On (x : πAb (suc n) (fiber∙ g) .fst)
    (cycle : Z.relative-first-differential n .fst x ≡ zero (πAb n (fiber∙ h) .snd)) where
    image = D.relative-to-cofiber (suc n) g .fst x
    Representatives = Σ[ y ∈ (S.A →∙ G.Cofiber) ]
      ((S.cl y ≡ image) × (δ ∘∙ y ≡ const∙ S.A W))
    private
      layer-zero : πAbMap k δ .fst image ≡ zero (πAb k W .snd)
      layer-zero = Z.layer-relative-comparison n x
        ∙ cong (homotopy-suspension (suc n) F.Cofiber .fst)
          (cong (D.relative-to-cofiber n h .fst) cycle ∙ IsGroupHom.pres1 (D.relative-to-cofiber n h .snd))
        ∙ IsGroupHom.pres1 (homotopy-suspension (suc n) F.Cofiber .snd)
      null : (y : S.A →∙ G.Cofiber) → S.cl y ≡ image → PT.∥ δ ∘∙ y ≡ const∙ S.A W ∥₁
      null y represents = Iso.fun ST.PathIdTrunc₀Iso (isoFunInjective (S.model W) _ _
        (sym (S.natural δ y) ∙ cong (πAbMap k δ .fst) represents ∙ layer-zero ∙ sym const-cl))
    abstract
      choose : PT.∥ Representatives ∥₁
      choose = PT.rec PT.squash₁ (λ { (y , eq) → PT.map (λ path → y , eq , path) (null y eq) })
        (S.representative G.Cofiber image)

      -- Retain the representative used by another pairing. The null is
      -- needed under a propositional elimination into the final obstruction.
      chosen-null : (y : S.A →∙ G.Cofiber) → S.cl y ≡ image → PT.∥ δ ∘∙ y ≡ const∙ S.A W ∥₁
      chosen-null = null
