{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedHeterogeneousSecondaryShift where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.ExactCouple.FiniteWindowNaturality as N
import HopfInvariantOne.Geometry.CanonicalTowerLoopShift as Loop
import HopfInvariantOne.Geometry.ShiftedTowerWindow as W
import HopfInvariantOne.Geometry.SingleLoopSecondaryShift as One

-- n indexes the actual heterogeneous relative window, so each step
-- raises n while removing exactly one outer loop on the six arrows.
module At (t : TowerSix ℓ-zero) where
  private
    module T (r : ℕ) = TowerSix (Loop.loop-tower r t)
  Boundaries : (r n : ℕ) → Type₀
  Boundaries r n = One.Row.Boundary (T.i₁ r) (2 + n) × (One.Row.Boundary (T.i₂ r) (suc n) ×
    (One.Row.Boundary (T.i₃ r) (suc n) × One.Row.Boundary (T.i₄ r) n))
  Steps : (r n : ℕ) → Type₀
  Steps zero n = Unit
  Steps (suc r) n = Boundaries r n × Steps r (suc n)
  WindowMap : (r n : ℕ) → Type₀
  WindowMap r n = N.SecondaryWindowMap (W.Window.window (Loop.loop-tower r t) n) (W.Window.window t (r + n))
  build : (r n : ℕ) → Steps r n → WindowMap r n
  build zero n _ = N.identity-window-map (W.Window.window t n)
  build (suc r) n ((one , two , three , four) , tail) =
    subst (λ d → N.SecondaryWindowMap (W.Window.window (Loop.loop-tower (suc r) t) n) (W.Window.window t d))
      (+-suc r n) (N.compose-window-maps (One.At.From.window (Loop.loop-tower r t) n one two three four)
        (build r (suc n) tail))
  module From (r n : ℕ) (steps : Steps r n) where
    open N.Induced (build r n steps) public using (sourceHomologyMap; targetHomologyMap; d2-naturality-hom)
