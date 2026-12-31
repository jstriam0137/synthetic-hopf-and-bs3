{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TowerProbeFibres where

-- Kill two words in the universal class before adjoining the
-- remaining parameters. The second relation retains its integral lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TowerProbe using (P; G)
open import SuspendedProjectiveClass using (K)
import SphereReductionDomain
import BinaryBockstein

module I = SphereReductionDomain.At 62
module β = BinaryBockstein.At 61
q : K 51 →∙ K 62
q = Sq⁺∙ 52 10 ∘∙ Sq⁺∙ 51 1
t : K 51 →∙ K 62
t = Sq⁺∙ 54 8 ∘∙ (Sq⁺∙ 52 2 ∘∙ Sq⁺∙ 51 1)
r : K 51 →∙ I.Z
r = β.β ∘∙ t
target = Product∙ (K 62) I.Z
f : K 51 →∙ target
f = (λ y → fst q y , fst r y) , λ i → snd q i , snd r i
V′ = fiber∙ f
j : V′ →∙ K 51
j = fst , refl
U₀ = Product∙ P (Product∙ V′ (K 48))
p : U₀ →∙ G
p = (λ z → fst z , fst j (fst (snd z)) , snd (snd z)) , refl
