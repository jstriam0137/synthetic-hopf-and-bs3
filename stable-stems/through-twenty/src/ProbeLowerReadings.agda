{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerReadings where

-- The first four tower equations impose the three constraints on
-- the measured rotation, for any representative of the early data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂)
open import SuspendedProjectiveClass using (K)
open import ProbeWideMark using (W; to-U)

open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeEquations using () renaming (module C to G₀)
import RelativeThirdCoordinate
import ProbeFifthBase
import ProbeLowerMeasurements
import ProbeLowerComponent
open import ProbeRotationColumns using (M; value; entry)
import ProbeLowerRaw
import ProbeWideObservation
import Cubical.Data.Nat
import ProbeLowerChoice
import ProbeFrontObservation
import ProbeFrontRotation
import ProbeEarlyPair
import ProbeRotationConstraints
import ProbeLowerSquare
Fits : (W →∙ M) → Type
Fits u = (SqRed⁺ 52 1 (coHomFun∙ 52 u ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53) ×
  (SqRed⁺ 53 2 (coHomFun∙ 53 u ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55) ×
  (coHomFun∙ 60 u value ≡ 0ₕ∙ 60)

open import ProbeContext using (U⁺)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization; Y)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
  open ProbeLowerComponent.Over tower using (base)
  open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

  open ProbeLowerRaw.Over tower using (Raw)
  open ProbeEarlyPair.Over tower using (Lower; Across; turn; Reach)
  open ProbeFrontRotation.Over X₃ o₃ using (b)
  open ProbeLowerMeasurements.Over tower using (Comparison; tail)
  open ProbeLowerChoice.Over tower using (at; Point)

  Total = Σ Lower Across
  abstract
    retreat : (x y : Lower) → x ≡ y → (p : Across y) →
      Σ[ q ∈ Across x ] Path Total (x , q) (y , p)
    retreat x y e p = transport (cong Across (sym e)) p ,
      λ i → e i , transport-filler (cong Across (sym e)) p (~ i)

  module For (reach : Reach) (v : Realization) where
    private module A = ProbeFrontObservation.Over.At tower reach v using (Choice; module Tail; exists)
    module V = ProbeWideObservation.Over.At tower v using (z; z₁; z₂; columns₁; columns₂; columns)
    module At-map (g : U⁺ →∙ Y) (l : Low g v) (p : Across (first g))
      (u : W →∙ M) (h : turn (first g) p ≡ fst u) (c₀ : A.Choice) where
      private
        abstract
          below : (n : Cubical.Data.Nat.ℕ) (z : Y →∙ K n) (d : isOfHLevel 61 (typ (K n))) →
            z ∘∙ (g ∘∙ to-U) ≡ z ∘∙ (b ∘∙ u)
          below n z d = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) (funExt λ w →
            A.Tail.below n z d c₀ (fst g (fst to-U w)) (fst tail w) (p w)
            ∙ cong (fst (z ∘∙ b)) (funExt⁻ h w))
          high : V.z ∘∙ (g ∘∙ to-U) ≡ V.z ∘∙ (b ∘∙ u)
          high = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) (funExt λ w →
            A.Tail.formula c₀ (fst g (fst to-U w)) (fst tail w) (p w)
            ∙ cong (fst (V.z ∘∙ b)) (funExt⁻ h w))

        module D = ProbeRotationConstraints.At.On to-U b g V.z₁ V.z₂ V.z
          V.columns₁ V.columns₂ V.columns (fst (snd (snd l))) (fst (snd (snd (snd l)))) (snd (snd (snd (snd l))))
          u (below 53 V.z₁ (isOfHLevelPlus 6 (hLevelEM ℤ/2 53)))
          (below 55 V.z₂ (isOfHLevelPlus 4 (hLevelEM ℤ/2 55))) high using (first; second; third)
      abstract
        valid : Fits u
        valid = D.first , D.second , D.third

    abstract
      obtain : (a : Input) → Raw v a → (p : Comparison) →
        T.∥ Σ[ e ∈ Point p a ] Fits (at p a , e) ∥₁
      obtain a (g , l , _ , e) p = T.map2
        (λ i t → i , At-map.valid g l (fst z) (at p a , i)
          (cong (λ y → turn (fst y) (snd y)) (snd z)) t)
        (ProbeLowerSquare.point {X = W} (at p a)) A.exists
        where
        z : Σ[ q ∈ Across (first g) ] Path Total (first g , q) (base a , p)
        z = retreat (first g) (base a) e p
