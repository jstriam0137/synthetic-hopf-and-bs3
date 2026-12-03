{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteDyadicHopfWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicFrobenius as Power
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Milnor
import HopfInvariantOne.Geometry.FiniteShiftedHopfSurvivor as Hopf
import HopfInvariantOne.Geometry.FirstLineWitnessDegrees as Degrees
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Line
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift

-- A single finite observation tower, at a suspension chosen for the proposed
-- sphere dimension. The source is the actual class selected by the Milnor read.
module At (n j extra w : ℕ) (hs : HSpace (S₊∙ (suc n))) (degree : 2 + n ≡ Power.twoPower j)
  (covers : 2 + n ≤ w) (room : w ≤ (3 + extra) + suc n) where
  private
    b = (2 + extra) + suc n
    q = Power.twoPower j
    ok = subst (_≤ w) degree covers
    module D = Degrees.Parameters n (5 + extra) using (p)
    module L = Line.Window b w room using (Continuation; presentation)
    align : D.p ≡ 2 + (b + q)
    align = sufficient ∙ cong (λ x → 2 + (b + x)) degree
      where
      sufficient : D.p ≡ 2 + (b + (2 + n))
      sufficient = solveℕ!
  open L public using (Continuation; presentation)
  module Actual (tail : Continuation) where
    module S = Line.Window.In.Actual b w room j ok tail using (module Q; generator; recognize; reads; equivalence)
    private
      module A = Hopf.At.Actual n extra w hs covers room tail using (survivor)
      module T = Hopf.At.Actual.F.Tower n extra w hs covers room tail using (earlyTower)
      module R = Hopf.Read T.earlyTower (2 + (b + q)) using (module Q; Survivor)
      actual : PT.∥ R.Survivor ∥₁
      actual = subst (λ t → PT.∥ Hopf.Read.Survivor T.earlyTower t ∥₁) align A.survivor
    Target = R.Q.Differential.TH.Homology
    abstract
      survives : S.Q.geometric-d₂ .fst S.generator ≡ R.Q.Differential.TH.Hg.0g
      survives = PT.rec (R.Q.Differential.TH.Hg.is-set _ _) (λ { (x , nz , zero) →
        cong (S.Q.geometric-d₂ .fst) (sym (S.recognize x nz)) ∙ zero }) actual

      -- Input in normalized Milnor coordinates, output in the actual tower.
      on-hⱼ : S.Q.geometric-d₂ .fst (invEq (S.equivalence .fst) (Milnor.class j))
        ≡ R.Q.Differential.TH.Hg.0g
      on-hⱼ = cong (S.Q.geometric-d₂ .fst)
        (sym (cong (invEq (S.equivalence .fst)) S.reads) ∙ retEq (S.equivalence .fst) S.generator)
        ∙ survives
