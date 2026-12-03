{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedTowerWindow where

-- A genuine heterogeneous-degree secondary window for an actual tower,
-- using precisely the canonical relative d1 already compared with
-- cofiber cohomology and finite EM coordinate coefficients.  The LES
-- exactness inputs are proved from the actual canonical fiber sequence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.ShiftedCanonicalLES
import HopfInvariantOne.Geometry.CanonicalLoopLES as Canonical
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Duality
import HopfInvariantOne.ExactCouple.FiniteWindow as W

module Window (tower : TowerSix ℓ-zero) (n : ℕ) where
  open TowerSix tower

  source = RelativeComplex.complex i₂ i₁ i₀ (suc n)
  target = RelativeComplex.complex i₄ i₃ i₂ n

  window : W.SecondaryWindow ℓ-zero
  W.SecondaryWindow.source window = source
  W.SecondaryWindow.target window = target
  W.SecondaryWindow.B window = πAb (2 + n) X₂
  W.SecondaryWindow.C window = πAb (2 + n) X₃
  W.SecondaryWindow.boundary window = πAbMap (2 + n) (Fiber.projection i₁)
  W.SecondaryWindow.step window = πAbMap (2 + n) i₂
  W.SecondaryWindow.layer window = Sequence.boundary i₃ (suc n)
  W.SecondaryWindow.priorBoundary window = πAbMap (2 + n) (Fiber.projection i₂)
  W.SecondaryWindow.nextLayer window = Sequence.boundary i₂ (suc n)
  W.SecondaryWindow.source-outgoing window x = sym (relative-first-as-boundary-projection i₂ i₁ (suc n) x)
  W.SecondaryWindow.target-incoming window x = sym (relative-first-as-boundary-projection i₃ i₂ (suc n) x)
  W.SecondaryWindow.boundary-source-incoming window = projection-first-zero i₁ i₀ (2 + n)
  W.SecondaryWindow.target-outgoing-layer window x =
    relative-first-as-boundary-projection i₄ i₃ n (Sequence.boundary i₃ (suc n) .fst x)
    ∙ cong (Sequence.boundary i₄ n .fst) (Sequence.projection-boundary-zero i₃ (suc n) x)
    ∙ IsGroupHom.pres1 (Sequence.boundary i₄ n .snd)
  W.SecondaryWindow.nextLayer-after-step window = Sequence.boundary-forward-zero i₂ (suc n)
  W.SecondaryWindow.exact-next-layer window = Sequence.kernel-boundary i₂ (suc n)
  W.SecondaryWindow.exact-step window = Canonical.Sequence.kernel-forward i₂ (2 + n)

  module Differential = W.Construction window

  geometric-d₂ : AbGroupHom Differential.SH.Homology Differential.TH.Homology
  geometric-d₂ = Differential.d2Hom

  -- Source relative degree is n+5 and target relative degree is n+4.
  -- The target is two filtration positions later.  The adjacent groups
  -- in the complexes retain exactly the corresponding degree shifts.
