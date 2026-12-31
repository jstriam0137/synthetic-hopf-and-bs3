{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseProbeInput where

-- Two formulas for the chosen reference, as paths of operations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; assocₖ; commₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive)

open import PointwiseAdem

open import TowerProbe using (G; p; v; r; a; x)
open import TowerProbeEquations using (m; module I)
open import ChosenProbe using (c)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import SuspendedProjectiveClass using (K)
import TwentyRelativeDomain as D
import PointwiseNinth as V
import PointwiseRight as W
import PointwiseProjective
import PointwiseBockstein
import ProbeCupChoice
import ProbeIntegralEquation
import IntegralModTwoSum

aux : G →∙ K 60
aux = D.add 60 (Sq⁺∙ 59 1 ∘∙ (Sq⁺∙ 51 8 ∘∙ v)) m

H : typ G → E 55
H u = fst I.s (fst c u)
Q : typ G → E 63
Q u = add 63 (W.Q (fst r u)) (V.Q (fst v u))

private
  module A = IntegralModTwoSum.At 54 using (reduction-add)
  module R = ProbeIntegralEquation.Given ProbeCupChoice.chosen using (right)
  module B = PointwiseBockstein.E using (β)
  L : E 51 → E 54
  L t = Sq⁺ 52 2 (Sq⁺ 51 1 t)

  abstract
    right : (u : typ G) → Sq⁺ 55 3 (fst I.s (fst R.right u)) ≡
      Sq⁺ 55 3 (Sq⁺ 54 1 (W.T (fst r u)))
    right u = cong (Sq⁺ 55 3) (A.reduction-add a₀ b₀)
      ∙ Sq⁺-additive 55 3 (fst I.s a₀) (fst I.s b₀)
      ∙ cong₂ (add 58) (λ i → fst (ProbeCupChoice.third i) (fst p u))
        (cong (Sq⁺ 55 3) (λ i → fst (PointwiseBockstein.comparison i) (W.T (fst r u))))
      ∙ lUnitₖ 58 _
      where
      a₀ : typ I.Z
      a₀ = fst ProbeCupChoice.chosen (fst p u)
      b₀ : typ I.Z
      b₀ = fst B.β (W.T (fst r u))

    third : (u : typ G) → Sq⁺ 51 3 (fst x u) ≡ Sq⁺ 51 3 (Sq⁺ 48 3 (fst r u))
    third u = Sq⁺-additive 51 3 (fst a (fst p u)) (Sq⁺ 48 3 (fst r u))
      ∙ cong (λ z → add 54 z (Sq⁺ 51 3 (Sq⁺ 48 3 (fst r u))))
        (λ i → fst (PointwiseProjective.third i) (fst p u)) ∙ lUnitₖ 54 _

    shuffle : (l b d e : E 60) →
      add 60 l (add 60 b (add 60 d e)) ≡ add 60 d (add 60 l (add 60 b e))
    shuffle l b d e = cong (add 60 l)
      (assocₖ 60 b d e ∙ cong (λ z → add 60 z e) (commₖ 60 b d) ∙ sym (assocₖ 60 d b e))
      ∙ assocₖ 60 l d (add 60 b e) ∙ cong (λ z → add 60 z (add 60 b e)) (commₖ 60 l d)
      ∙ sym (assocₖ 60 d l (add 60 b e))

abstract
  high : (u : typ G) → W.R (H u) ≡ W.R (Sq⁺ 54 1 (W.T (fst r u)))
  high u = cong (Sq⁺ 58 6)
    (cong (Sq⁺ 55 3) (A.reduction-add (fst B.β t) (fst R.right u))
      ∙ Sq⁺-additive 55 3 (fst I.s (fst B.β t)) (fst I.s (fst R.right u))
      ∙ cong₂ (add 58) (cong (Sq⁺ 55 3) (λ i → fst (PointwiseBockstein.comparison i) t)
        ∙ W.mixed (fst v u)) (right u) ∙ lUnitₖ 58 _)
    where
    t : E 54
    t = L (fst v u)

  low : (u : typ G) → fst aux u ≡ add 60 (W.M (fst r u)) (V.N (fst v u))
  low u = cong (λ d → add 60 l (add 60 b (add 60 d e))) (cong (Sq⁺ 54 6) (third u))
    ∙ shuffle l b (W.M (fst r u)) e
    where
    l b e : E 60
    l = Sq⁺ 59 1 (Sq⁺ 51 8 (fst v u))
    b = Sq⁺ 54 6 (L (fst v u))
    e = Sq⁺ 52 8 (Sq⁺ 51 1 (fst v u))

  formula : (u : typ G) → Sq⁺ 60 4 (fst aux u) ≡ add 64 (W.R (H u)) (Sq⁺ 63 1 (Q u))
  formula u = cong (Sq⁺ 60 4) (low u)
    ∙ Sq⁺-additive 60 4 (W.M (fst r u)) (V.N (fst v u))
    ∙ cong₂ (add 64) (W.formula (fst r u) ∙ cong (λ t → add 64 t (Sq⁺ 63 1 (W.Q (fst r u)))) (sym (high u)))
      (V.fourth (fst v u))
    ∙ sym (assocₖ 64 (W.R (H u)) _ _)
    ∙ cong (add 64 (W.R (H u))) (sym (Sq⁺-additive 63 1 (W.Q (fst r u)) (V.Q (fst v u))))
