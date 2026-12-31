{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FirstOccurrenceTwo where

-- S² is exceptional. The Hopf fibration shifts the first odd-primary
-- stem by one, and its generator is the Hopf projection of the marked
-- class of S³. In particular S² has no p-torsion in stem 2p−3.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _^_)
open import Cubical.Data.Nat.Order using (_<_; pred-≤-pred)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import HopfLiftDesuspension using (lift-over-sphere)
open import FirstWordRange using (Units)
open import PrimeUnits using (Prime; units)
open import PrimaryVanishing using (Free)
open import MultipleLift using (module By)
import SphereLoopGenerator
import PrimaryVanishing
import FirstSuspension
import FirstOccurrence
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import HopfFaithful

module Hopf (n : ℕ) where
  post = π'∘∙Hom (suc (suc n)) HopfMap
  private
    abstract
      onto : isSurjective post
      onto = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
        let (u , e) = lift-over-sphere n f in T.∣ S.∣ u ∣₂ , cong S.∣_∣₂ e ∣₁

  chart : GroupEquiv (π'Gr (suc (suc n)) (S₊∙ 3)) (π'Gr (suc (suc n)) (S₊∙ 2))
  chart = BijectionIsoToGroupEquiv (bijIso post (HopfFaithful.At.injective (suc n)) onto)

module With (q : ℕ) (u : Units q) where
  module Spheres = FirstOccurrence.With q u using (module Base; nonzero)
  module Base = Spheres.Base
  open Base using (p; C)
  module V = PrimaryVanishing.At p
  t₀ = 3 + q · 2
  G = π'Gr (2 + t₀) (S₊∙ 2)

  abstract
    below : (t : ℕ) → t < t₀ → Free p (π'Gr (2 + t) (S₊∙ 2))
    below zero _ = V.via (Hopf.chart 0) (SphereLoopGenerator.free 2 (2 + q))
    below (suc t) h = V.via (Hopf.chart (suc t)) (Base.below t (pred-≤-pred h))

    below-power : (t : ℕ) → t < t₀ → (a : ℕ) → Free (p ^ a) (π'Gr (2 + t) (S₊∙ 2))
    below-power t h = V.powers {G = π'Gr (2 + t) (S₊∙ 2)} (below t h)

  module A = FirstSuspension.Image p Base.comm (π'-comm (suc t₀) {A = S₊∙ 2})
    (Hopf.post t₀) (By.equivalence p (Hopf.chart t₀))
  open A public using (module Primary; map)
  open A.Given Base.reduced public using (equivalence; reduced; reduce)

  chart : GroupEquiv C Primary.group
  chart = A.Given.chart Base.reduced Base.chart

  generator : fst G
  generator = fst map Base.generator

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = refl

  alive : ¬ generator ≡ GroupStr.1g (snd G)
  alive h = Spheres.nonzero chart (Σ≡Prop (λ _ → GroupStr.is-set (snd G) _ _) h)

module At (q : ℕ) (prime : Prime (3 + q)) = With q (units q prime)
