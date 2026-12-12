{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Pairs.PairComposition where

open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Boundary.Evaluation.CanonicalComparison as Compose

module Construction {ℓ : Level} {X A M B : Type ℓ}
  (unit : X → A) (environment : A → M) (constant : X → B) where
  Packet = Σ (X → M) (NormalizedMap unit)
  standard : Packet
  standard = (λ x → environment (unit x)) , environment , (λ x → refl)
  record Interface (p : Packet) : Type ℓ where
    field
      pull : NormalizedMap (fst p) constant → NormalizedMap unit constant
      compare : (model native : NormalizedMap (fst p) constant) (end : NormalizedMap unit constant)
        → model ≡ native → pull native ≡ end
        → composeNormalized unit (fst p) constant (snd p) model ≡ end
  base : Interface standard
  Interface.pull base = strictPrecomposeNormalized unit environment constant
  Interface.compare base = Compose.comparison unit environment constant
  named : (p : Packet) → Id.Identity standard p → Interface p
  named p path = Id.cast Interface path base
