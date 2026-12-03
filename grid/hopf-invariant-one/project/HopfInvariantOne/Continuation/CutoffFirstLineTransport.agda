{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CutoffFirstLineTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.Cutoff17InjectiveTargetRead as Unique
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.DyadicInjectiveGeneratorRead as Generator
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Geometry.WangForwardValueAt as Value
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Continuation.WangTargetInjection as Inject

Nonzero : (A : AbGroup ℓ-zero) → A .fst → Type₀
Nonzero A x = x ≡ AbGroupStr.0g (A .snd) → ⊥

module At (r w : ℕ) (room : w ≤ 53 + r) (tail : Source.Window.Continuation (52 + r) w room) where
  private
    b = 52 + r
    module S = Sphere.Window.At (53 + r) w room 5 using (first)
    module T = Real.SixLayerRealization (Six.Window.Selected.actual (53 + r) w room (S.first , tail)) using (earlyTower)
    module Q (s : ℕ) = Shift.Window T.earlyTower s using (source; target; geometric-d₂)
    module B = Target.At b w room tail using (module Bar)
    grade : 2 + (b + 16) ≡ r + 70
    grade = solveℕ!
    SH TH : ℕ → AbGroup ℓ-zero
    SH s = H.Construction.Homology (Q.source s)
    TH s = H.Construction.Homology (Q.target s)

  Single Hit : ℕ → Type₀
  Single s = (x y : SH s .fst) → Nonzero (SH s) x → Nonzero (SH s) y → x ≡ y
  Hit s = (x : SH s .fst) → Nonzero (SH s) x → Nonzero (TH s) (Q.geometric-d₂ s .fst x)

  module AtSixteen (inside : 16 ≤ w) where
    private module D = Source.Window.In.Actual b w room 4 inside tail using (recognize; generator)
    abstract
      single : Single (r + 70)
      single = subst Single grade (λ x y p q → D.recognize x p ∙ sym (D.recognize y q))

    module Read (within : 17 ≤ w) (choice : B.Bar.Comparison) where
      private
        module V = Value.Window.From b w room tail choice 0 within using (observe; value)
        module U = Unique.From (TH (2 + (b + 16))) V.observe (Inject.At.injective b w room tail choice 0 within)
      abstract
        base : Hit (r + 70) → V.value inside ≡ Wang.At.expected 0
        base hit = U.reads _ ((subst Hit (sym grade) hit) D.generator
          (Generator.At.nonzero b w room 4 inside tail))
