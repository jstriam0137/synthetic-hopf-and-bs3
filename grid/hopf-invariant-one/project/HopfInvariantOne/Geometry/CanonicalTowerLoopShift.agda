{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalTowerLoopShift where

-- Literal loop-shift compatibility in the coherent canonical window.
-- Both its maps and its secondary differential are transported together;
-- no claim about an independently normalized boundary is substituted.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.CanonicalTowerWindow as CW
import HopfInvariantOne.ExactCouple.FiniteWindow as W

private
  variable
    ℓ : Level

loop-iterate : (k r : ℕ) (X : Pointed ℓ)
  → (Ω^ k) ((Ω^ r) X) ≡ (Ω^ (k + r)) X
loop-iterate zero r X = refl
loop-iterate (suc k) r X = cong Ω (loop-iterate k r X)

loop-iterate-map : {A B : Pointed ℓ} (k r : ℕ) (f : A →∙ B)
  → PathP (λ i → loop-iterate k r A i →∙ loop-iterate k r B i)
    (Ω^→ k (Ω^→ r f)) (Ω^→ (k + r) f)
loop-iterate-map zero r f = refl
loop-iterate-map (suc k) r f i = Ω→ (loop-iterate-map k r f i)

loop-tower : (r : ℕ) → TowerSix ℓ → TowerSix ℓ
TowerSix.X₀ (loop-tower r tower) = (Ω^ r) (TowerSix.X₀ tower)
TowerSix.X₁ (loop-tower r tower) = (Ω^ r) (TowerSix.X₁ tower)
TowerSix.X₂ (loop-tower r tower) = (Ω^ r) (TowerSix.X₂ tower)
TowerSix.X₃ (loop-tower r tower) = (Ω^ r) (TowerSix.X₃ tower)
TowerSix.X₄ (loop-tower r tower) = (Ω^ r) (TowerSix.X₄ tower)
TowerSix.X₅ (loop-tower r tower) = (Ω^ r) (TowerSix.X₅ tower)
TowerSix.i₀ (loop-tower r tower) = Ω^→ r (TowerSix.i₀ tower)
TowerSix.i₁ (loop-tower r tower) = Ω^→ r (TowerSix.i₁ tower)
TowerSix.i₂ (loop-tower r tower) = Ω^→ r (TowerSix.i₂ tower)
TowerSix.i₃ (loop-tower r tower) = Ω^→ r (TowerSix.i₃ tower)
TowerSix.i₄ (loop-tower r tower) = Ω^→ r (TowerSix.i₄ tower)

loop-tower-compose : (k r : ℕ) (tower : TowerSix ℓ)
  → loop-tower k (loop-tower r tower) ≡ loop-tower (k + r) tower
TowerSix.X₀ (loop-tower-compose k r tower i) = loop-iterate k r (TowerSix.X₀ tower) i
TowerSix.X₁ (loop-tower-compose k r tower i) = loop-iterate k r (TowerSix.X₁ tower) i
TowerSix.X₂ (loop-tower-compose k r tower i) = loop-iterate k r (TowerSix.X₂ tower) i
TowerSix.X₃ (loop-tower-compose k r tower i) = loop-iterate k r (TowerSix.X₃ tower) i
TowerSix.X₄ (loop-tower-compose k r tower i) = loop-iterate k r (TowerSix.X₄ tower) i
TowerSix.X₅ (loop-tower-compose k r tower i) = loop-iterate k r (TowerSix.X₅ tower) i
TowerSix.i₀ (loop-tower-compose k r tower i) = loop-iterate-map k r (TowerSix.i₀ tower) i
TowerSix.i₁ (loop-tower-compose k r tower i) = loop-iterate-map k r (TowerSix.i₁ tower) i
TowerSix.i₂ (loop-tower-compose k r tower i) = loop-iterate-map k r (TowerSix.i₂ tower) i
TowerSix.i₃ (loop-tower-compose k r tower i) = loop-iterate-map k r (TowerSix.i₃ tower) i
TowerSix.i₄ (loop-tower-compose k r tower i) = loop-iterate-map k r (TowerSix.i₄ tower) i

module Shift (tower : TowerSix ℓ) (n k r : ℕ) where
  module Looped = CW.Window (loop-tower r tower) n k
  module Shifted = CW.Window tower n (k + r)

  -- The canonical window with loop parameter k is definitionally the
  -- parameter-zero window of the k-fold looped tower.  Hence a single
  -- genuine tower path compares every group, differential and exactness
  -- witness at once.
  window-path : Looped.window ≡ Shifted.window
  window-path = cong (λ T → CW.Window.window T n zero)
    (loop-tower-compose k r tower)

  source-homology-path : Looped.Differential.SH.Homology
    ≡ Shifted.Differential.SH.Homology
  source-homology-path i = W.Construction.SH.Homology (window-path i)

  target-homology-path : Looped.Differential.TH.Homology
    ≡ Shifted.Differential.TH.Homology
  target-homology-path i = W.Construction.TH.Homology (window-path i)

  -- A dependent equality of the actual AbGroup homomorphisms, along the
  -- displayed actual homology-group paths.  This is the complete d₂
  -- shift for this chosen model, including its degree convention.
  d₂-loop-shift : PathP (λ i → AbGroupHom (source-homology-path i) (target-homology-path i))
    Looped.geometric-d₂ Shifted.geometric-d₂
  d₂-loop-shift i = W.Construction.d2Hom (window-path i)
