{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangCommonBase where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+ˡ; zero-≤)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.MilnorCoassociativity as Align
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.WangWindowDegrees as Bounds
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Window
import HopfInvariantOne.Geometry.WangCommonForwardValues as Values
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Geometry.WangForwardValueAt as Read
import HopfInvariantOne.Continuation.WangCutoffBase as Cut
open import HopfInvariantOne.Continuation.BelowOctonionicWitness using (octonionic-hspace)

private
  AtGrade : ℕ → ℕ → Type₀
  AtGrade w b = (room : w ≤ suc b) (within : 17 ≤ w) (inside : 16 ≤ w)
    (tail : Source.Window.Continuation b w room) (choice : Target.At.Bar.Comparison b w room tail) →
    Read.Window.From.value b w room tail choice 0 within inside ≡ Wang.At.expected 0

  at-cutoff : (w r : ℕ) → AtGrade w (52 + r)
  at-cutoff w r room within inside tail choice =
    Cut.At.On.From.base r w room within tail choice inside octonionic-hspace

module At (k n : ℕ) (degree : 2 + n ≡ P.twoPower (5 + k)) (hs : HSpace (S₊∙ (suc n))) where
  private
    module W = Window.At n (5 + k) degree using (b; D; room; module WithHopf)
    module V = Values.At k n degree hs using (module On)
    module B = Bounds.Step 0 (5 + k) (≤-+ˡ {k = 4} (zero-≤ {n = suc k})) using (source; target)
    shift = 6 · n + 96
    grade : 52 + shift ≡ W.b
    grade = solveℕ!
    inside : 16 ≤ W.D
    inside = subst (_≤ W.D) (Align.twoPower-agrees 4) B.source
  module On (tail : W.WithHopf.Continuation hs) (choice : V.On.Comparison tail) where
    abstract
      base : V.On.From.Base tail choice
      base = subst (AtGrade W.D) grade (at-cutoff W.D shift) W.room B.target inside tail choice
