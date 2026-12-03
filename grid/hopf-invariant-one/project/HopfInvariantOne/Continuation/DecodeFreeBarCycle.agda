{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DecodeFreeBarCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarCupEvaluation as Eval
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Comparison.Homology as H

module At (range : G.Cutoffs) (d s : ℕ) where
  private
    p = suc s
    module C = Cobar.In.Cohomology range d s
    module F = H.Construction C.target
    module M = N.Cohomology d s
    module B = Bar.In range d
    chart = Cobar.In.Term.chart range d
    isoH = C.homology-equivalence
  module From (v : F.Cycles .fst) where
    private
      x = invEq (chart p .fst) (v .fst)
      selected : chart p .fst .fst x ≡ v .fst
      selected = secEq (chart p .fst) _
      closed : N.d d p .fst x ≡ AbGroupStr.0g (N.N d (suc p) .snd)
      closed = isoFunInjective (equivToIso (chart (suc p) .fst)) _ _
        (Cobar.In.Step.commutes range d p x ∙ cong (Cobar.In.Step.differential range d p .fst) selected
          ∙ v .snd ∙ sym (IsGroupHom.pres1 (chart (suc p) .snd)))
    cycle : M.Cycles .fst
    cycle = x , closed
    abstract
      on-class : invEq (isoH .fst) (F.class v) ≡ M.class cycle
      on-class = cong (invEq (isoH .fst)) (cong F.class (H.Construction.cycle≡ C.target (sym selected)))
        ∙ retEq (isoH .fst) (M.class cycle)
      evaluates : (z : B.B p .fst) → G.In.At.comparison range p d .fst .fst (cycle .fst) .fst z ≡
        v .fst .fst .fst (B.unit-leading p .fst z)
      evaluates z = sym (Eval.In.Term.evaluate range p d x (B.unit-leading p .fst z))
        ∙ cong (λ u → u .fst .fst (B.unit-leading p .fst z)) selected
