{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeEquations where

-- The high equations have degree 64. We keep the lower integral
-- equation separate so that its nullhomotopy records an integral
-- class on the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TowerProbe using (G; v; x; w)
open import TowerProbeFibres using (U₀) renaming (p to proj)
open import TwentyRelativeDomain using (add)
open import SuspendedProjectiveClass using (K)
import SphereReductionDomain
import ProjectiveAxisClasses

module I = SphereReductionDomain.At 54
module C = ProjectiveAxisClasses.Maps G x v w
Integral = Σ[ c ∈ (G →∙ I.Z) ] ∣ I.s ∘∙ c ∣₂ ≡ C.h

y : G →∙ K 52
y = Sq⁺∙ 51 1 ∘∙ v
z : G →∙ K 60
z = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 51 3 ∘∙ x)
m : G →∙ K 60
m = add 60 (Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 52 2 ∘∙ y))
  (add 60 z (Sq⁺∙ 52 8 ∘∙ y))

eighth : G →∙ K 64
eighth = add 64 (Sq⁺∙ 62 2 ∘∙ (Sq⁺∙ 61 1 ∘∙ w))
  (add 64 (Sq⁺∙ 60 4 ∘∙ z) (Sq⁺∙ 56 8 ∘∙ (Sq⁺∙ 52 4 ∘∙ y)))
fourth : G →∙ K 64
fourth = Sq⁺∙ 60 4 ∘∙ m

target = Product∙ I.Z (Product∙ (K 64) (K 64))

module From (c : G →∙ I.Z) where
  equations : G →∙ target
  equations = (λ t → fst c t , fst eighth t , fst fourth t)
    , λ i → snd c i , snd eighth i , snd fourth i

  f : U₀ →∙ target
  f = equations ∘∙ proj
  U = fiber∙ f

  p₀ : U →∙ U₀
  p₀ = fst , refl

  to-G : U →∙ G
  to-G = proj ∘∙ p₀
