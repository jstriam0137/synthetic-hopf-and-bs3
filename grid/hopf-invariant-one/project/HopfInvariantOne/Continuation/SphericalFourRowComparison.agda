{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalFourRowComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Continuation.ShiftedBarHomotopy as H
import HopfInvariantOne.Continuation.ShiftedFactorGhosts as Ghost
import HopfInvariantOne.Continuation.ShiftedBarHomotopyEvaluation as Compare
import HopfInvariantOne.Continuation.SphericalQuotientBarForm as Form

module At (b w h : ℕ) (fits : w ≤ suc b) (small : w ≤ 3 + h) (below : h ≤ b)
  (s : Canonical.Factor.Continuation (suc b) w fits) (range : Grading.Cutoffs) where
  private
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module S = H.At F.X F.step range w 1 using (Row; Lower)
    module G = Ghost.At b w fits s range 1 using (bounds; Head; insert)
    module P = Compare.At F.X F.step range w 1 2 (3 + h) small using (module Compare)
    Z = PointedArrow.Cofiber (F.step 3)
    ε = PointedArrow.quotient (F.step 3)
    V : ℕ → Type₀
    V i = coHomRed (2 + i) ℤ/2 Z
  module Rows (l v : S.Row 3 (3 + h) small) (ll : S.Lower 3 (3 + h) small l) (vv : S.Lower 3 (3 + h) small v)
    (same : G.Head 3 (3 + h) small l v ll vv) where
    private
      data′ = G.insert 3 (3 + h) small l v ll vv (G.bounds h below) same
    module On (r : ℕ) (ok : r ≤ w) (m : ℕ) (e : 3 + (h + r) ≡ m) (x : πAb m (F.X 3) .fst) where
      private
        module T = Form.At.Along (F.step 4) (F.step 3) (3 + (h + r)) m e x
        module U = P.Compare l v ll vv data′ r ok T.form
        module B = Bar.In range r using (B; boundary)
        t : πAb m Z .fst
        t = πAbMap m ε .fst x
      abstract
        agrees : (z : B.B 4 .fst) → B.boundary 3 .fst z ≡ AbGroupStr.0g (B.B 3 .snd) →
          Ev.Evaluation.evaluate ℤ/2 m (subst V e (l r ok .fst z)) .fst t ≡
          Ev.Evaluation.evaluate ℤ/2 m (subst V e (v r ok .fst z)) .fst t
        agrees z closed = sym (T.reads (l r ok .fst z)) ∙ U.agrees T.incoming z closed ∙ T.reads (v r ok .fst z)
