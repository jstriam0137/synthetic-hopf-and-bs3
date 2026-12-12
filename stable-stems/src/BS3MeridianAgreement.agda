{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BS3MeridianAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed using (_→∙_; _≃∙_; Pointed)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedRetract; isConnectedSubtr)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import MeridianAgreement as Generic
open import LoopComparison using (Agreement; projections; module D)
open import BS3OctonionicProjection using (projection)

private
  module At {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B) where
    module G = Generic.On (S₊∙ 3) B e (isConnectedSubtr 2 2 (sphereConnected 3))
    result = G.agreement (isConnectedRetract 3 (invEq (fst e)) (fst (fst e)) (secEq (fst e))
      (isConnectedSubtr 3 1 (sphereConnected 3)))

loop-projection : S₊∙ 15 →∙ S₊∙ 8
loop-projection = D.LoopOctonion.projection

abstract
  -- The truncation surrounds a single homotopy on all triples.
  agreement : PT.∥ Agreement ∥₁
  agreement = At.result D.BS3∙ D.sphere-to-loops

  pointed-comparison : PT.∥ projection ≡ loop-projection ∥₁
  pointed-comparison = PT.map projections agreement

  compare : ∀ {ℓ} {A : Type ℓ} → isSet A → (f : (S₊∙ 15 →∙ S₊∙ 8) → A) →
    f projection ≡ f loop-projection
  compare set f = PT.rec (set _ _) (cong f) pointed-comparison

  pointed-class : ST.∣ projection ∣₂ ≡ ST.∣ loop-projection ∣₂
  pointed-class = compare ST.squash₂ ST.∣_∣₂
