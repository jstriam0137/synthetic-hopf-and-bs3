{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43HighInput where

-- The pointwise restriction of the comparison object, and the
-- actual high-axis calibration including its primary summand.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.HITs.PropositionalTruncation as T
open import PointwiseAdem using (E; add)
open IsGroupHom
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import SuspendedProjectiveClass using (K)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
open import R43Fold using (scale)

open import TowerProbeComparison using (X; module I)
open import ProbeComparisonEntries using (jv; χ)
open import ProbeCalibrationAxes using (fromᵥ)
open import ProbeR43Letters using (q)
open import ProbeR43Square using (Bridge)
import ProbeR43Joined as Joined
import ProbeJointInput
import ProbeChosenIntegral
import ProbeCalibratedSpace
import ProbeR43High as V₀
import R43HighChange as Change
import ProbeR43HighWords as High
import TowerProbeSecond as Second
import EMTrackArithmetic as Arith

axis : typ X → E 60
axis x = Sq⁺ 50 10 (Sq⁺ 47 3 (fst χ x))
term : Bridge → Bool → typ X → E 60
term h i x = add 60 (scale 60 (axis x) i) (Joined.On.defect h x)

module A = Arith.On 58 (K 51) Second.χv′
module M = A.M
private
  module U = ProbeCalibratedSpace.Using ProbeChosenIntegral.chosen using (third)
  abstract
    fifth : (x : E 51) → fst ProbeCalibratedSpace.fifth (fst jv x) ≡ Sq⁺ 51 2 x
    fifth x = cong (add 53 (Sq⁺ 51 2 x)) (snd (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 47 2 ∘∙ I.s)))
      ∙ rUnitₖ 53 _
    sixth : (x : E 51) → snd (snd (fst q (fst jv x))) ≡ 0ₖ 59
    sixth x = ProbeJointInput.cancel 59 (Sq⁺ 51 8 x) _ (snd (Sq⁺∙ 47 12 ∘∙ I.s))

abstract
  along : (x : E 51) → fst q (fst jv x) ≡ fst fromᵥ x
  along x i = snd U.third i , fifth x i , sixth x i

  mark : (h : Bridge) (i : Bool) → M.Mark (λ x → term h i (fst jv x)) (Change.C.term (V₀.On.bit h))
  mark h i = A.drop-left (A.R.constant (scale 60 (axis (pt X)) i)) (V₀.On.mark h)
