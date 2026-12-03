{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangOneSidedObstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-refl; ≤-trans; ≤-sucℕ; isProp≤)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicFrobenius as P
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystem using (twoPower-standard)
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.WangCobarTargets as Nonzero
import HopfInvariantOne.Algebra.WangThirdLine as Span
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Window
import HopfInvariantOne.Geometry.WangCommonForwardValues as Values
import HopfInvariantOne.Geometry.FiniteDyadicTargetValue as Actual
import HopfInvariantOne.Geometry.FiniteJoinFifteenExclusion as Fifteen
import HopfInvariantOne.Comparison.ClassificationFromHigherDyadicExclusion as Primary
import HopfInvariantOne.Continuation.WangCommonBase as Base
open import HopfInvariantOne.Continuation.BelowOctonionicWitness using (octonionic-hspace)
open import HopfInvariantOne.Target using (HopfInvariantOneStatement)

private
  module Induct (T : ℕ → AbGroup ℓ-zero) (named : (a : ℕ) → T a .fst)
    (last : ℕ) (v : (a : ℕ) → a ≤ last → T a .fst) where
    private module G (a : ℕ) = AbGroupStr (T a .snd)

    -- This implication is required only on the indicated predecessor and
    -- on a vanishing successor. Both arguments are paths of actual reads.
    Forces : Type₀
    Forces = (a : ℕ) (h : suc a ≤ last) → v a (≤-trans ≤-sucℕ h) ≡ named a →
      v (suc a) h ≡ G.0g (suc a) → ⊥

    module From (base : v 0 zero-≤ ≡ named 0) (forces : Forces)
      (span : (a : ℕ) (x : T (suc a) .fst) →
        PT.∥ (x ≡ G.0g (suc a)) ⊎ (x ≡ named (suc a)) ∥₁) where
      named-read : (a : ℕ) (h : a ≤ last) → v a h ≡ named a
      named-read zero h = cong (v 0) (isProp≤ h zero-≤) ∙ base
      named-read (suc a) h = PT.rec (G.is-set (suc a) _ _)
        (λ { (inl z) → Empty.rec (forces a h (named-read a (≤-trans ≤-sucℕ h)) z)
           ; (inr p) → p }) (span a (v (suc a) h))

module At (k n : ℕ) (degree : 2 + n ≡ P.twoPower (5 + k))
  (hs : HSpace (S₊∙ (suc n))) where
  private
    module W = Window.At n (5 + k) degree using (extra; D; room; covers; module WithHopf)
    module T = W.WithHopf hs using (Continuation; presentation)
    module V = Values.At k n degree hs using (module On)

  module On (tail : T.Continuation) (choice : V.On.Comparison tail) where
    private
      module R = V.On.From tail choice using (values; observe; computes)
      module I = Induct Wang.At.Target Wang.At.expected (suc k) R.values
      module E = Actual.At.On n (5 + k) W.extra W.D hs degree W.covers W.room tail
        using (vanishes)
    open I public using (Forces)
    abstract
      excludes : Forces → ⊥
      excludes forces = Nonzero.At.target-nonzero (suc k)
        (sym (I.From.named-read (Base.At.On.base k n degree hs tail choice) forces
          Span.At.third-line (suc k) ≤-refl)
        ∙ sym R.computes ∙ cong (R.observe .fst) E.vanishes
        ∙ IsGroupHom.pres1 (R.observe .snd))

  Steps : Type₀
  Steps = (tail : T.Continuation) (choice : V.On.Comparison tail) → On.Forces tail choice

  exclude : Steps → ⊥
  exclude steps = PT.rec Empty.isProp⊥ (λ tail → PT.rec Empty.isProp⊥
    (λ c → On.excludes tail c (steps tail c)) (V.On.comparison tail)) T.presentation

-- A conditional consumer. The geometric proof supplies only the indicated
-- adjacent implications on the selected finite windows.
classification : ((k n : ℕ) (degree : 2 + n ≡ P.twoPower (5 + k))
  (hs : HSpace (S₊∙ (suc n))) → At.Steps k n degree hs) → HopfInvariantOneStatement
classification steps = Primary.With.classification (Fifteen.excludes-fifteen octonionic-hspace)
  λ k n degree hs → let e = degree ∙ sym (twoPower-standard (5 + k))
                    in At.exclude k n e hs (steps k n e hs)
