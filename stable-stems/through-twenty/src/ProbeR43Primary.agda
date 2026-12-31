{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Primary where

open import Cubical.Data.Unit using (tt)

-- On W all the universal primary words with source r, and the
-- integral sixth square, have specified nulls. The two remaining
-- primary words give a common, fixed, degree-60 map.
open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive)
open import PointwiseAdem using (E; add)
open import Cubical.Foundations.Pointed
open import TowerProbe using (r; a; p; v; x)
open import TowerProbeComparison using (g; c)
open import ProbeComparisonEntries using (χ)
open import ProbeWideMark using (W; π)
open import R43PrimaryWords
import ProbeInputAlong
import ProbeColumnNull
import PointwiseReduction
import PointwiseProjective

source = g ∘∙ π
U = fst (χ ∘∙ π)
X = fst (x ∘∙ source)
V = fst (v ∘∙ source)
R = fst (r ∘∙ source)

axis : typ W → E 60
axis w = Sq⁺ 50 10 (Sq⁺ 47 3 (U w))

private
  module At (w : typ W) where
    b = ProbeInputAlong.low (fst π w) (snd w)
    abstract
      closed₀ : Sq⁺ 47 1 (U w) ≡ 0ₖ 48
      closed₀ i = fst (PointwiseReduction.At.reduction 46 i) (fst c (fst π w))
      closed₁ : Sq⁺ 51 1 (Sq⁺ 47 4 (U w)) ≡ 0ₖ 52
      closed₁ = cong (Sq⁺ 51 1) (sym (fst (snd b))) ∙ fst b

      small : Sq⁺ 51 9 (Sq⁺ 48 3 (R w)) ≡ 0ₖ 60
      small = sym (Sq⁺-additive 51 9 (fst a (fst p (fst source w))) (Sq⁺ 48 3 (R w))
          ∙ cong (λ z → add 60 z (Sq⁺ 51 9 (Sq⁺ 48 3 (R w))))
              (λ i → fst (PointwiseProjective.odd 9 tt i)
                (fst p (fst source w)))
          ∙ lUnitₖ 60 _)
        ∙ cong (Sq⁺ 51 9) (fst (snd b)) ∙ ninth (U w) closed₁

abstract
  r₅ : (w : typ W) → left (Sq⁺ 48 5 (R w)) ≡ 0ₖ 60
  r₅ w = left₅ (R w) ∙ At.small w

  r₄₂ : (w : typ W) → right (Sq⁺ 50 4 (Sq⁺ 48 2 (R w))) ≡ 0ₖ 60
  r₄₂ w = right₄₂ (R w) ∙ At.small w

  u₆ : (w : typ W) → left (Sq⁺ 47 6 (U w)) ≡ 0ₖ 60
  u₆ w = cong left (sixth (U w) (At.closed₀ w))
    ∙ ProbeColumnNull.closed-square _ (At.closed₁ w) ∙ ninth (U w) (At.closed₁ w)

  u₄₂ : (w : typ W) → left (Sq⁺ 49 4 (Sq⁺ 47 2 (U w))) ≡ axis w
  u₄₂ w = ProbeColumnNull.on-integral (U w) (At.closed₀ w) (At.closed₁ w)

  v₂ : (w : typ W) → left (Sq⁺ 51 2 (V w)) ≡ axis w
  v₂ w = cong left (snd (snd (At.b w))) ∙ u₄₂ w
