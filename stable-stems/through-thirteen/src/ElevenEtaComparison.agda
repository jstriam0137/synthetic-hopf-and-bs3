{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaComparison where

-- The two remaining charts are linked. The binary part of any
-- generator in π₁₆(S⁵) supplies the missing ninth-stem choice.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import MuProduct using (module Right)
open import ElevenToNine using (read; choice)
open import ElevenEtaResidue using (Live; odd; from-root)
open import ElevenEtaBracket using (Comparison; live)
open import ThreeByThree using (Period)
open import EleventhDescent using (A)
open import ElevenSixths using (SixthRoot)
open import NineDetector using (Choice)
open import ChosenCharts using (All)
open import OctonionicInvolution using (a)
import QuaternionicReadout as R
import ElevenEtaMiddle as M
import ElevenEtaLift as L
import ElevenEtaRaise as D
import ElevenEtaShuffle
import ElevenEtaLow as Low
import NineSplitting as N
import NineKernel as K
import TwelfthFourthTest as U
import TwelfthQuaternionicTest as Q
import TwelfthFifthImage as W
import TwelfthLower
import ElevenQuadratic
import ElevenRootChart
import ElevenFive
import DiagonalCharts
open IsGroupHom

private
  module B = GroupStr (snd U.A)
  module Y = GroupStr (snd TwelfthLower.AtSix.A)
  module C = GroupStr (snd Q.C)

  abstract
    depends : (x y : fst U.A) → fst U.E x ≡ fst U.E y → fst Q.read x ≡ fst Q.read y
    depends x y t = GroupTheory.·CancelR Q.C (C.inv (fst Q.read y))
      (cong (fst Q.read x C.·_) (sym (presinv (snd Q.read) y))
        ∙ sym (pres· (snd Q.read) x (B.inv y))
        ∙ Q.kills (x B.· B.inv y) (pres· (snd U.E) x (B.inv y)
          ∙ cong₂ Y._·_ t (presinv (snd U.E) y) ∙ Y.·InvR _)
        ∙ sym (C.·InvR (fst Q.read y)))

abstract
  -- One may use any desuspension of xη₁₆ to calculate the readout.
  formula : (x : fst A) (y : fst U.A) →
    fst (Right.by-η (S₊∙ 5) 13) x ≡ fst U.E y →
    fst (fst (Stem.step 9 0)) (fst (fst N.stable) (fst read x)) ≡
      fst D.up (fst (R.At.top 14) y)
  formula x y t = cong (fst (iterate 17 8 3)) (sym (Q.first _)
    ∙ depends (fst Q.axis _) y (secEq (fst W.split) _ ∙ t)
    ∙ cong (fst (iterate 15 6 2)) (sym (R.At.formula 14 y)))

  comparison : Comparison
  comparison = T.rec T.squash₁ (λ { (y , m , n) → T.map
    (λ { (x , t) → x , subst ElevenEtaShuffle.J.R.InBracket (sym (formula x y t))
      (D.At.send a M.mark _ n) })
    (L.At.lift-product R.w a Low.suspends y m) }) Low.inhabited

  nonzero : Live
  nonzero = live comparison

binary : (x : fst A) → ¬ Period 252 A x → Choice
binary x p = choice x (λ u → nonzero (sym (odd x p) ∙ u))

quadratic : ElevenQuadratic.Null → Choice
quadratic p = binary (ElevenQuadratic.With.x p) (ElevenQuadratic.With.full-order-at-two p)

complete : SixthRoot → All
complete = from-root nonzero

from-chart : GroupEquiv ElevenFive.Factors A → All
from-chart e = record (complete (ElevenRootChart.from-chart e)) { sixteen-five = e }

section : (e : GroupEquiv ElevenFive.Factors A) → All.sixteen-five (from-chart e) ≡ e
section e = refl

module FromBinary (x : fst A) (p : ¬ Period 252 A x) =
  DiagonalCharts.FromChoice (binary x p)
