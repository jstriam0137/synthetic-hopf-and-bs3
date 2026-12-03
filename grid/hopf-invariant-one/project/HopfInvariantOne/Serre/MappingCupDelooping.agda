{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.MappingCupDelooping where

-- The cup-loop identity uses exactly the coefficient equivalence which
-- defines the actual finite Serre tower, including its pointed map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Algebra.Ring
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Serre.EMCupLoop as CupLoop
import HopfInvariantOne.Serre.MappingCupPairing as Cup
import HopfInvariantOne.Serre.MappingTowerLoops as TowerLoops
import HopfInvariantOne.Geometry.SmashMapping as Smash
open PlusBis

module Construction {ℓX ℓR : Level} (X : Type ℓX) (R : Ring ℓR) where
  module C = CupLoop.Construction X R
  module P (n : ℕ) = TowerLoops.Pointwise X (Ring→AbGroup R) n

  abstract
    delooping-agrees : (n : ℕ) → ≃∙map (P.mapping-delooping n) ≡ C.delooping n
    delooping-agrees n = →∙Homogeneous≡ (isHomogeneousPath _ refl)
      (P.mapping-delooping-function n)

  right-curried : (n m : ℕ)
    → C.Mapping (suc n) →∙ (C.Mapping (suc m)
      →∙ Ω (C.Mapping (suc (suc n +' suc m))) ∙)
  right-curried n m = CupLoop.loop-evaluation
    (C.Mapping (suc m)) (C.Mapping (suc (suc n +' suc m)))
    ∘∙ (Ω→ (C.positive-curried (suc n) m) ∘∙ ≃∙map (P.mapping-delooping (suc n)))

  abstract
    actual-tower-cup-loop : (n m : ℕ)
      → ≃∙map (P.mapping-delooping (suc n +' suc m))
          ∘∙ Cup.Construction.pairing X R (suc n) (suc m)
        ≡ Smash.uncurry (right-curried n m)
    actual-tower-cup-loop n m =
      cong (_∘∙ Cup.Construction.pairing X R (suc n) (suc m))
        (delooping-agrees (suc n +' suc m))
      ∙ C.actual-stability n m
      ∙ cong Smash.uncurry
        (cong (λ h → CupLoop.loop-evaluation
          (C.Mapping (suc m)) (C.Mapping (suc (suc n +' suc m)))
          ∘∙ (Ω→ (C.positive-curried (suc n) m) ∘∙ h))
          (sym (delooping-agrees (suc n))))
