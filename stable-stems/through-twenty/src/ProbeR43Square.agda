{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Square where

-- Commute the comparison square on the full product. The reduction
-- of the projective cup lift has a unique homotopy component, since
-- the preceding reduced cohomology group is zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive)
open import PointwiseAdem using (E; add)
open import PointwiseRightAdem using (sq-4-3-48; sq-1-4-50)
open import TowerProbe using (P; G; p; v; r; a; b)
open import TowerProbeComparison using (X; g) renaming (c to letter)
open import TowerProbeEquations using (module I)
open import ProbeComparisonEntries using (χ; jv)
open import ChosenProbe using (c)
open import ProbeCalibratedSpace using (module Using)
open import ProbeJointInput using (module L)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import EMTrackComponents
import PointwiseReduction
import PointwiseBockstein as B
import ProbeCupChoice as Cup
import ProbeIntegralEquation
import ProbeChosenIntegral as T₀
import TowerProbeLines
import R43SecondarySquare as S
import R43Comparison as R

private
  module A = ProbeIntegralEquation.Addition using (reduction-add)
  module U = Using T₀.chosen using (third)
  module Path = EMTrackComponents.At ℤ/2 53 P using (module D; module Gap)
  open Path.D.On P using (Track)
Bridge = Track (fst (I.s ∘∙ Cup.chosen)) (fst b)

abstract
  exists : T.∥ Bridge ∥₁
  exists = T.map (λ h z i → fst (h i) z) (Iso.fun ST.PathIdTrunc₀Iso Cup.agrees)

module Choice = Path.Gap TowerProbeLines.gap54 {fst (I.s ∘∙ Cup.chosen)} {fst b} exists

y : typ X → S.Y
y t = fst U.third t , fst ProbeCalibratedSpace.fifth t
z : typ X → S.Z
z t = fst c (fst g t)

private
  l d : typ G → E 54
  l t = Sq⁺ 52 2 (Sq⁺ 51 1 (fst v t))
  d t = Sq⁺ 50 4 (Sq⁺ 48 2 (fst r t))

  u : typ G → E 51
  u t = fst L.s (fst T₀.map t)
  module J = ProbeIntegralEquation.Given Cup.chosen using (right)

  abstract
    right : (h : Bridge) (t : typ G) → fst I.s (fst J.right t) ≡ Sq⁺ 51 4 (u t)
    right h t = A.reduction-add (fst Cup.chosen (fst p t)) (fst B.E.β (d t))
      ∙ cong₂ (add 55) (h (fst p t)) ((λ i → fst (B.comparison i) (d t))
          ∙ sq-1-4-50 (Sq⁺ 48 2 (fst r t)) ∙ sym (sq-4-3-48 (fst r t)))
      ∙ sym (Sq⁺-additive 51 4 (fst a (fst p t)) (Sq⁺ 48 3 (fst r t)))
      ∙ cong (Sq⁺ 51 4) (λ i → fst (T₀.reduces (~ i)) t)

    reduces : (h : Bridge) (t : typ G) →
      fst I.s (fst c t) ≡ add 55 (Sq⁺ 53 2 (Sq⁺ 51 2 (fst v t))) (Sq⁺ 51 4 (u t))
    reduces h t = A.reduction-add (fst B.E.β (l t)) (fst J.right t)
      ∙ cong₂ (add 55) ((λ i → fst (B.comparison i) (l t)) ∙ sym (R.primary (fst v t))) (right h t)

    closed : (t : typ X) → Sq⁺ 47 1 (fst χ t) ≡ 0ₖ 48
    closed t i = fst (PointwiseReduction.At.reduction 46 i) (fst letter t)

abstract
  square : (h : Bridge) (t : typ X) → S.a (y t) ≡ S.b (z t)
  square h t i = (R.first (u (fst g t)) (fst χ t)
      (λ i → fst (PointwiseReduction.At.reduction 50 i) (fst T₀.map (fst g t))) (closed t)) i ,
    (R.second (u (fst g t)) (fst v (fst g t)) (fst χ t) (closed t) ∙ sym (reduces h (fst g t))) i

  -- The integral term and the last input are constant along v.
  -- Keep this observation at track level for the later calibration.
  left-v : (h : Bridge) (x : E 51) →
    cong fst (square h (fst jv x)) ≡ cong fst (square h (pt X))
  left-v h x = refl

module With (h : Bridge) where
  module At (t : typ X) = S.At (y t) (z t) (square h t)
  defect : typ X → E 60
  defect t = At.obstruction t
