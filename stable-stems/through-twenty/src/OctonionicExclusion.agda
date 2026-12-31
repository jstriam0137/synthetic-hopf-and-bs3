{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicExclusion where

-- Run the spherical Wang argument with any supplied multiplication
-- on S⁷. The same multiplication handles the fifteenth sphere and
-- the bottom of every longer window. The adjacent implication and
-- the last vanishing test come from the Hopf invariant one package.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using
  (_≤_; ≤-+ˡ; zero-≤; ≤-refl; ≤-trans; ≤-sucℕ; isProp≤)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Target using (HopfInvariantOneStatement)
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystem using (twoPower-standard)
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.MilnorCoassociativity as Align
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.WangCobarTargets as Nonzero
import HopfInvariantOne.Algebra.WangThirdLine as Span
import HopfInvariantOne.Algebra.WangWindowDegrees as Bounds
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Window
import HopfInvariantOne.Geometry.WangCommonForwardValues as Values
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Geometry.WangForwardValueAt as Read
import HopfInvariantOne.Geometry.FiniteDyadicTargetValue as Actual
import HopfInvariantOne.Geometry.FiniteJoinFifteenExclusion as Fifteen
import HopfInvariantOne.Comparison.ClassificationFromHigherDyadicExclusion as Primary
import HopfInvariantOne.Continuation.WangCutoffBase as Cut
import HopfInvariantOne.Continuation.WangAdjacentSphericalStep as Step

private
  Start : ℕ → ℕ → Type₀
  Start w b = (room : w ≤ suc b) (within : 17 ≤ w) (inside : 16 ≤ w)
    (tail : Source.Window.Continuation b w room) (c : Target.At.Bar.Comparison b w room tail) →
    Read.Window.From.value b w room tail c 0 within inside ≡ Wang.At.expected 0

  start : HSpace (S₊∙ 7) → (w r : ℕ) → Start w (52 + r)
  start g w r room within inside tail c = Cut.At.On.From.base r w room within tail c inside g

  module At (g : HSpace (S₊∙ 7)) (k n : ℕ) (degree : 2 + n ≡ P.twoPower (5 + k))
    (h : HSpace (S₊∙ (suc n))) where
    module W = Window.At n (5 + k) degree using (extra; D; room; covers; b; module WithHopf)
    module V = Values.At k n degree h using (module On)
    module B = Bounds.Step 0 (5 + k) (≤-+ˡ {k = 4} (zero-≤ {n = suc k})) using (source; target)
    module U = W.WithHopf h using (Continuation; presentation)
    r = 6 · n + 96
    grade : 52 + r ≡ W.b
    grade = solveℕ!
    inside : 16 ≤ W.D
    inside = subst (_≤ W.D) (Align.twoPower-agrees 4) B.source

    module On (tail : U.Continuation) (c : V.On.Comparison tail) where
      module R = V.On.From tail c using (values; observe; computes; Base)
      module L = Actual.At.On n (5 + k) W.extra W.D h degree W.covers W.room tail using (vanishes)
      abstract
        base : R.Base
        base = subst (Start W.D) grade (start g W.D r) W.room B.target inside tail c

        hits : (i : ℕ) (u : i ≤ suc k) → R.values i u ≡ Wang.At.expected i
        hits zero u = cong (R.values 0) (isProp≤ u zero-≤) ∙ base
        hits (suc i) u = T.rec (AbGroupStr.is-set (snd (Wang.At.Target (suc i))) _ _)
          (λ { (inl z) → Empty.rec (Step.At.On.From.excludes k n degree h tail c i u
                 (hits i (≤-trans ≤-sucℕ u)) z)
             ; (inr p) → p }) (Span.At.third-line i (R.values (suc i) u))

        contradiction : ⊥
        contradiction = Nonzero.At.target-nonzero (suc k)
          (sym (hits (suc k) ≤-refl) ∙ sym R.computes ∙ cong (fst R.observe) L.vanishes
            ∙ IsGroupHom.pres1 (snd R.observe))

    excludes : ⊥
    excludes = T.rec Empty.isProp⊥ (λ t → T.rec Empty.isProp⊥ (On.contradiction t)
      (V.On.comparison t)) U.presentation

abstract
  classification : HSpace (S₊∙ 7) → HopfInvariantOneStatement
  classification g = Primary.With.classification (Fifteen.excludes-fifteen g)
    λ k n degree h → At.excludes g k n (degree ∙ sym (twoPower-standard (5 + k))) h
