{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerRotation where

-- A middle rotation with the two low squares zero preserves all
-- four lower equations, the fixed front and the integral coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂)
open import AdamsTerms using (H)
open import ChosenProbe using (c; reads)

open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeEquations using () renaming (module C to G₀)
import RelativeThirdCoordinate
import ProbeFifthBase
import ProbeLowerMeasurements
import ProbeLowerComponent
open import ProbeRotationColumns using (M; entry)
import ProbeRotationArrival
import ProbeRotationAction
import ProbePlusComparison
import ProbeLowerVanishing
import ProbeLowerRaw
import ProbeWideObservation
import ProbeShiftEarly
open import ProbeContext using (U⁺)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization; Y)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
  open ProbeLowerComponent.Over tower using (base)
  open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

  open ProbeLowerRaw.Over tower using (Raw)
  module E = ProbeShiftEarly.Over X₃ o₃ using (shift; change; reads; along)
  cu = ProbePlusComparison.On.base (c , reads)
  shift : Input → (U⁺ →∙ M) → Input
  shift a r u = E.shift (fst k u) (a u) (fst r u)
  First : (U⁺ →∙ M) → Type
  First r = coHomFun∙ 53 r (SqRed⁺ 52 1 ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53
  Second : (U⁺ →∙ M) → Type
  Second r = coHomFun∙ 55 r (SqRed⁺ 53 2 ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55

  module At-map (g : U⁺ →∙ Y) (r : U⁺ →∙ M) where
    module A = ProbeRotationArrival.Over.Change X₃ o₃ g r using (shift; module Preserves)
    open A public using () renaming (shift to h)
    abstract
      preserves : (a : Input) → first g ≡ base a → first h ≡ base (shift a r)
      preserves a p = funExt λ u → E.reads (fst g u) (fst r u)
        ∙ cong (λ z → E.change z (fst r u)) (funExt⁻ p u)

    module For (v : Realization) where
      private
        module V = ProbeWideObservation.Over.At tower v using (z; z₁; z₂; columns₁; columns₂; columns)
        module B = ProbeRotationAction.Over.On.Given X₃ o₃ g r cu using (formula)
        module G = AbGroupStr (snd (H U⁺ 55))

      abstract
        second : ∣ V.z₂ ∘∙ g ∣₂ ≡ 0ₕ∙ 55 → ∣ V.z₂ ∘∙ h ∣₂ ≡ 0ₕ∙ 55 → Second r
        second p q = sym (B.formula 55 (25 , refl) ∣ V.z₂ ∣₂
          ∙ cong₂ G._+_ p (cong (coHomFun∙ 55 r) V.columns₂) ∙ G.+IdL _) ∙ q
        retain : First r → Second r → Low g v → Low h v
        retain i j (p , e₀ , e₁ , e₂ , e₃) = (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ p) ,
          (L.row₀ (fst (v (0 , tt))) ∙ e₀) , (L.row₁ V.z₁ V.columns₁ ∙ e₁) ,
          (L.row₂ V.z₂ V.columns₂ ∙ e₂) , (L.row₃ V.z V.columns ∙ e₃)
          where module L = A.Preserves cu i j (ProbeLowerVanishing.third r j) using (row₀; row₁; row₂; row₃)
  abstract
    apply : (v : Realization) (a : Input) (r : U⁺ →∙ M) → First r → Second r → Raw v a → Raw v (shift a r)
    apply v a r i j (g , l , t , p) =
      At-map.h g r , At-map.For.retain g r v i j l , t , At-map.preserves g r a p
