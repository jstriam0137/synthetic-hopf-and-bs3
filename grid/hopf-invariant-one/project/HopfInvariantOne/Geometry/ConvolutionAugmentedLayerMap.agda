{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ConvolutionAugmentedLayerMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMTowerSix using (SixLayerRealization)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SpecifiedLayerCochainMap as Layer
import HopfInvariantOne.Geometry.ConvolutionSixLayerLift as Lift

module Window {X Y : TowerSix ℓ-zero} (map : TowerSixMap X Y) where
  private
    module S = TowerSix X
    module T = TowerSix Y
    module M = TowerSixMap map
  module First = Layer.Pair S.i₁ S.i₀ T.i₁ T.i₀ M.on₂ M.on₁ M.on₀ (sym M.square₁) (sym M.square₀) using (chain; module H; module L)
  module Second = Layer.Pair S.i₂ S.i₁ T.i₂ T.i₁ M.on₃ M.on₂ M.on₁ (sym M.square₂) (sym M.square₁) using (chain; module H; module L)
  module Third = Layer.Pair S.i₃ S.i₂ T.i₃ T.i₂ M.on₄ M.on₃ M.on₂ (sym M.square₃) (sym M.square₂) using (chain; module H; module L)
  module Fourth = Layer.Pair S.i₄ S.i₃ T.i₄ T.i₃ M.on₅ M.on₄ M.on₃ (sym M.square₄) (sym M.square₃) using (chain; module H; module L)

module At (C : ℕ → Pointed₀) (step : (s : ℕ) → C (suc s) →∙ C s)
  (upper : ℕ → ℕ) (descending : (s : ℕ) → upper (suc s) ≤ upper s) where
  private module L = Lift.At C step upper descending using (module E; module From)
  module From (base : L.E.W.BaseSurjective) (augmentation : L.E.W.AugmentationExact) (higher : L.E.W.HigherExact)
    {Y : Pointed₀} {L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates} (U : SixLayerRealization Y L₀ L₁ L₂ L₃ L₄ L₅) (φ₀ : C 0 →∙ Y) where
    private module F = L.From base augmentation higher U φ₀ using (Whole; module On)
    module On (choice : F.Whole) where
      private
        early = choice .fst
        module M = TowerSixMap early
        late = F.On.Completed.late early (choice .snd .snd)
        module R = TowerSix (SixLayerRealization.earlyTower U)
        module Initial = Layer.Arrow (step 0) R.i₀ M.on₁ M.on₀ (sym M.square₀) using (map; augmented)
      -- Five adjoining chain squares cover the six actual layer maps; the
      -- overlapping two windows contain the same squares by construction.
      module Early = Window early using (module First; module Second; module Third; module Fourth)
      module Final = Window.Fourth late using (chain; module H; module L)
      abstract
        augmented : (d : ℕ) (x : coHomRed d ℤ/2 (Cof.PointedArrow.Cofiber R.i₀)) →
          coHomFun∙ d (Cof.PointedArrow.quotient (step 0)) (Initial.map d .fst x) ≡ coHomFun∙ d φ₀ (coHomFun∙ d (Cof.PointedArrow.quotient R.i₀) x)
        augmented d x = Initial.augmented d x ∙ cong (λ h → coHomFun∙ d h (coHomFun∙ d (Cof.PointedArrow.quotient R.i₀) x)) (choice .snd .fst)
