{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteCofiberChartNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality as Agreement
import HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation as Pair
import HopfInvariantOne.Geometry.SpecifiedLayerCochainMap as Map
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as L
import HopfInvariantOne.Geometry.LoopedCofiberSuspendedPairing as Loops

module Cell {X : Pointed₀} {S : EMCoordinates} (obs : Observations X S) (n : ℕ) where
  module F = Full.Layer obs n using (Coverage; π; Q; evaluate; module Complete)
  module In (coverage : F.Coverage) where
    private module C = F.Complete coverage using (chart; evaluates)
    read = C.chart .fst .fst
    abstract
      computes : (x : F.π .fst) (u : coHomRed (3 + n) ℤ/2 F.Q) → read x .fst .fst u
        ≡ Dual.relative-evaluation n (Stage.projection obs) u .fst x
      computes x u = cong (λ z → z .fst .fst u) (C.evaluates x)
        ∙ sym (Agreement.StageAgreement.evaluation-agrees obs n u x)

module At {X Y : Pointed₀} {S T : EMCoordinates} (p : Observations X S) (q : Observations Y T) where
  private
    module S₁ = Stage p using (next; projection)
    module T₁ = Stage q using (next; projection)
  module Ordinary (a : S₁.next →∙ T₁.next) (b : X →∙ Y) (e : b ∘∙ S₁.projection ≡ T₁.projection ∘∙ a) (n : ℕ) where
    private
      module C = Pair.At S₁.projection T₁.projection a b e using (module S; module In)
      module M = Map.Arrow S₁.projection T₁.projection a b e using (map)
      module D = Cell p n using (module F; module In)
      module R = Cell q n using (module F; module In)
    module Covered (low : D.F.Coverage) (high : R.F.Coverage) where
      abstract
        pairing : (x : D.F.π .fst) (u : coHomRed (3 + n) ℤ/2 R.F.Q) →
          D.In.read low x .fst .fst (M.map (3 + n) .fst u) ≡ R.In.read high (πAbMap n C.S.T.on-fiber .fst x) .fst .fst u
        pairing x u = D.In.computes low x _ ∙ C.In.pairing n x u ∙ sym (R.In.computes high _ u)
  module Looped (r : ℕ) (a : S₁.next →∙ (Ω^ r) T₁.next) (b : X →∙ (Ω^ r) Y)
    (e : Ω^→ r T₁.projection ∘∙ a ≡ b ∘∙ S₁.projection) (n : ℕ) where
    private
      module P = Loops.At S₁.projection T₁.projection r a b e n using (Representatives; pairing; original; induced-relative)
      module M = L.Square S₁.projection T₁.projection r a b e using (pull)
      module D = Cell p n using (module F; module In)
      module R = Cell q (r + n) using (module F; module In)
    module Covered (low : D.F.Coverage) (high : R.F.Coverage) where
      abstract
        pairing : P.Representatives → (x : D.F.π .fst) (u : coHomRed (r + (3 + n)) ℤ/2 R.F.Q) →
          D.In.read low x .fst .fst (M.pull (3 + n) .fst u) ≡ R.In.read high (P.induced-relative x) .fst .fst (P.original u)
        pairing rep x u = D.In.computes low x _ ∙ P.pairing rep u x ∙ sym (R.In.computes high _ _)
