{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SecondaryStrictRepresentative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Group.Base using (πIso)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Realization)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Strict
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Continuation.SecondaryRelativeLift as Rel

-- Use the fiber over the image of the basepoint, as required by the
-- native join. Both equalities of the corrected representative survive.
module At {X : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EMCoordinates}
  (tower : Realization X L₀ L₁ L₂ L₃ L₄) (n : ℕ) where
  private
    module R = Realization tower
    module D = Shift.Window.Differential R.tower n
    a = 2 + n
    i₁ = R.S₁.projection
    i₂ = R.S₂.projection
    hom₁ = stage-homogeneous {X = R.X₁} {L = L₁} R.observations₁
    hom₂ = stage-homogeneous {X = R.X₂} {L = L₂} R.observations₂
    module S = Strict.At i₂ i₁ hom₂ (suc n)
    e = πIso S.change (suc a) .fst

  module On (x : D.SH.Cycles .fst) where
    module P = Rel.At.On R.tower n hom₁ x
    Admissible = PT.∥ Σ[ y ∈ πAb a (fiber∙ S.strict) .fst ]
      Σ[ v ∈ πAb a R.X₄ .fst ]
        ((πAbMap a S.read .fst y ≡ x .fst) ×
         (πAbMap a (F.projection S.strict) .fst y ≡ πAbMap a R.S₃.projection .fst v)) ∥₁

    choose : P.L.Vanishes → Admissible
    choose zero-d₂ = PT.map convert (P.choose zero-d₂)
      where
      convert : _ → Σ[ y ∈ πAb a (fiber∙ S.strict) .fst ] Σ[ v ∈ πAb a R.X₄ .fst ]
        ((πAbMap a S.read .fst y ≡ x .fst) ×
         (πAbMap a (F.projection S.strict) .fst y ≡ πAbMap a R.S₃.projection .fst v))
      convert (z , v , short , absolute) = y , v ,
        (map-compose a (F.pre-fiber i₁ i₂) (≃∙map S.change) y
          ∙ cong (πAbMap a (F.pre-fiber i₁ i₂) .fst) (secEq e z) ∙ short) ,
        (cong (λ m → πAbMap a m .fst y) (sym S.projection)
          ∙ map-compose a (F.projection S.h) (≃∙map S.change) y
          ∙ cong (πAbMap a (F.projection S.h) .fst) (secEq e z) ∙ absolute)
        where y = invEq e z

  module For (u : D.SH.Homology .fst) where
    Representatives = PT.∥ Σ[ x ∈ D.SH.Cycles .fst ]
      ((D.SH.class x ≡ u) × On.Admissible x) ∥₁

    choose : D.d2 u ≡ D.TH.Hg.0g → Representatives
    choose killed = PT.map (λ { (x , eq) →
      x , eq , On.choose x (cong D.d2 eq ∙ killed) }) (D.SH.class-surjective u)
