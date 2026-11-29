{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalTourFinite where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; false≢true; _≟_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isEmbedding-inl)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.DiagonalHexagon as H
import SyntheticGeometry.BS3.Octahedral.DiagonalOrientationFinite as F
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnFinite as Half
import SyntheticGeometry.BS3.Octahedral.DiagonalTourProperty as P
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnProperty as Iter
import SyntheticGeometry.BS3.Octahedral.ThreeCycle as T
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W

code : H.CornerLabel → ℕ
code (S.x₀ , false) = 0
code (S.x₀ , true) = 1
code (S.x₁ , false) = 2
code (S.x₁ , true) = 3
code (S.x₂ , false) = 4
code (S.x₂ , true) = 5
same : H.CornerLabel → H.CornerLabel → Bool
same x y = code x ≡ᵇ code y
same-refl : (x : H.CornerLabel) → same x x ≡ true
same-refl (S.x₀ , false) = refl
same-refl (S.x₀ , true) = refl
same-refl (S.x₁ , false) = refl
same-refl (S.x₁ , true) = refl
same-refl (S.x₂ , false) = refl
same-refl (S.x₂ , true) = refl

module Transfer (next : S.Axis → S.Axis)
  (ci : isEquiv (F.Actual.corner-map next)) (fi : isEquiv (F.Actual.face-map next))
  (dc : H.CornerLabel × Bool → H.DartLabel) (df : H.FaceLabel × Bool → H.DartLabel)
  (sc : (x : H.CornerLabel × Bool) → F.corner-map next (dc x) ≡ x)
  (sf : (x : H.FaceLabel × Bool) → F.face-map next (df x) ≡ x) where
  module Steps = Half.Steps next ci fi dc df sc sf
  module Inc = P.Incidence S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool) _≟_ next ci fi
  finite-advance : H.CornerLabel → H.CornerLabel
  finite-advance c = F.corner-label (df (fst (dc (c , true)) , false))
  step-beta : (x : H.CornerLabel) → Inc.advance (H.corner-to x) ≡ H.corner-to (finite-advance x)
  step-beta x = invEq (cong (inl {B = H.Actual.Face}) , isEmbedding-inl _ _)
    (Steps.iterate-beta 2 (inl x))
  iterate-beta : (n : ℕ) (x : H.CornerLabel)
    → Iter.iterate Inc.advance n (H.corner-to x) ≡ H.corner-to (Iter.iterate finite-advance n x)
  iterate-beta zero x = refl
  iterate-beta (suc n) x = cong (Iter.iterate Inc.advance n) (step-beta x)
    ∙ iterate-beta n (finite-advance x)
  different : (n : ℕ) (x : H.CornerLabel) → same (Iter.iterate finite-advance n x) x ≡ false
    → ¬ (Iter.iterate Inc.advance n (H.corner-to x) ≡ H.corner-to x)
  different n x test p = false≢true (sym test
    ∙ cong (λ y → same y x) (invEq (congEquiv F.corner-equivalence) (sym (iterate-beta n x) ∙ p))
    ∙ same-refl x)
  module Finish (test₁ : (x : H.CornerLabel) → same (finite-advance x) x ≡ false)
    (test₂ : (x : H.CornerLabel) → same (finite-advance (finite-advance x)) x ≡ false)
    (test₃ : (x : H.CornerLabel) → same (finite-advance (finite-advance (finite-advance x))) x ≡ false) where
    on-labels : (x : H.CornerLabel) → Count.Avoids Inc.advance (H.corner-to x) 3 (Inc.advance (H.corner-to x))
    on-labels x = different 1 x (test₁ x) , different 2 x (test₂ x) , different 3 x (test₃ x) , tt*
    module Extend = W.DependentEquivalence (λ x → Count.Avoids Inc.advance x 3 (Inc.advance x))
    no-return : (x : H.Actual.Corner) → Count.Avoids Inc.advance x 3 (Inc.advance x)
    no-return = Extend.induction F.corner-equivalence on-labels

module Cycle (ci : isEquiv (F.Actual.corner-map T.cycle)) (fi : isEquiv (F.Actual.face-map T.cycle)) where
  module Proof = Transfer T.cycle ci fi F.cycle-corner-inverse F.cycle-face-inverse F.cycle-corner-section F.cycle-face-section
  open Proof using (finite-advance)
  test1 : (x : H.CornerLabel) → same (finite-advance (x)) x ≡ false
  test1 (S.x₀ , false) = refl
  test1 (S.x₀ , true) = refl
  test1 (S.x₁ , false) = refl
  test1 (S.x₁ , true) = refl
  test1 (S.x₂ , false) = refl
  test1 (S.x₂ , true) = refl
  test2 : (x : H.CornerLabel) → same (finite-advance (finite-advance (x))) x ≡ false
  test2 (S.x₀ , false) = refl
  test2 (S.x₀ , true) = refl
  test2 (S.x₁ , false) = refl
  test2 (S.x₁ , true) = refl
  test2 (S.x₂ , false) = refl
  test2 (S.x₂ , true) = refl
  test3 : (x : H.CornerLabel) → same (finite-advance (finite-advance (finite-advance (x)))) x ≡ false
  test3 (S.x₀ , false) = refl
  test3 (S.x₀ , true) = refl
  test3 (S.x₁ , false) = refl
  test3 (S.x₁ , true) = refl
  test3 (S.x₂ , false) = refl
  test3 (S.x₂ , true) = refl
  open Proof.Finish test1 test2 test3 public using (no-return)

module Reverse (ci : isEquiv (F.Actual.corner-map T.reverse)) (fi : isEquiv (F.Actual.face-map T.reverse)) where
  module Proof = Transfer T.reverse ci fi F.reverse-corner-inverse F.reverse-face-inverse F.reverse-corner-section F.reverse-face-section
  open Proof using (finite-advance)
  test1 : (x : H.CornerLabel) → same (finite-advance (x)) x ≡ false
  test1 (S.x₀ , false) = refl
  test1 (S.x₀ , true) = refl
  test1 (S.x₁ , false) = refl
  test1 (S.x₁ , true) = refl
  test1 (S.x₂ , false) = refl
  test1 (S.x₂ , true) = refl
  test2 : (x : H.CornerLabel) → same (finite-advance (finite-advance (x))) x ≡ false
  test2 (S.x₀ , false) = refl
  test2 (S.x₀ , true) = refl
  test2 (S.x₁ , false) = refl
  test2 (S.x₁ , true) = refl
  test2 (S.x₂ , false) = refl
  test2 (S.x₂ , true) = refl
  test3 : (x : H.CornerLabel) → same (finite-advance (finite-advance (finite-advance (x)))) x ≡ false
  test3 (S.x₀ , false) = refl
  test3 (S.x₀ , true) = refl
  test3 (S.x₁ , false) = refl
  test3 (S.x₁ , true) = refl
  test3 (S.x₂ , false) = refl
  test3 (S.x₂ , true) = refl
  open Proof.Finish test1 test2 test3 public using (no-return)

cycle-reverse-label : (d : H.DartLabel)
  → F.Actual.bit (λ j → T.cycle (T.cycle j)) (H.dart-to d) ≡ not (F.Actual.bit T.cycle (H.dart-to d))
cycle-reverse-label ((S.x₀ , false) , false) = refl
cycle-reverse-label ((S.x₀ , false) , true) = refl
cycle-reverse-label ((S.x₀ , true) , false) = refl
cycle-reverse-label ((S.x₀ , true) , true) = refl
cycle-reverse-label ((S.x₁ , false) , false) = refl
cycle-reverse-label ((S.x₁ , false) , true) = refl
cycle-reverse-label ((S.x₁ , true) , false) = refl
cycle-reverse-label ((S.x₁ , true) , true) = refl
cycle-reverse-label ((S.x₂ , false) , false) = refl
cycle-reverse-label ((S.x₂ , false) , true) = refl
cycle-reverse-label ((S.x₂ , true) , false) = refl
cycle-reverse-label ((S.x₂ , true) , true) = refl
module cycle-Extend = W.DependentEquivalence
  (λ d → F.Actual.bit (λ j → T.cycle (T.cycle j)) d ≡ not (F.Actual.bit T.cycle d))
cycle-property : P.StepProperty S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool) _≟_ T.cycle
cycle-property = Cycle.no-return , cycle-Extend.induction F.dart-equivalence cycle-reverse-label

reverse-reverse-label : (d : H.DartLabel)
  → F.Actual.bit (λ j → T.reverse (T.reverse j)) (H.dart-to d) ≡ not (F.Actual.bit T.reverse (H.dart-to d))
reverse-reverse-label ((S.x₀ , false) , false) = refl
reverse-reverse-label ((S.x₀ , false) , true) = refl
reverse-reverse-label ((S.x₀ , true) , false) = refl
reverse-reverse-label ((S.x₀ , true) , true) = refl
reverse-reverse-label ((S.x₁ , false) , false) = refl
reverse-reverse-label ((S.x₁ , false) , true) = refl
reverse-reverse-label ((S.x₁ , true) , false) = refl
reverse-reverse-label ((S.x₁ , true) , true) = refl
reverse-reverse-label ((S.x₂ , false) , false) = refl
reverse-reverse-label ((S.x₂ , false) , true) = refl
reverse-reverse-label ((S.x₂ , true) , false) = refl
reverse-reverse-label ((S.x₂ , true) , true) = refl
module reverse-Extend = W.DependentEquivalence
  (λ d → F.Actual.bit (λ j → T.reverse (T.reverse j)) d ≡ not (F.Actual.bit T.reverse d))
reverse-property : P.StepProperty S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool) _≟_ T.reverse
reverse-property = Reverse.no-return , reverse-Extend.induction F.dart-equivalence reverse-reverse-label

canonical : (next : S.Axis → S.Axis) → ((j : S.Axis) → ¬ (next j ≡ j))
  → ((j : S.Axis) → next (next (next j)) ≡ j)
  → P.StepProperty S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool) _≟_ next
canonical next free period with T.classify next free period
... | inl p = subst (P.StepProperty S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool) _≟_) (sym p) cycle-property
... | inr p = subst (P.StepProperty S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool) _≟_) (sym p) reverse-property
standard : P.Property S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool)
standard decide next free period = subst (λ decide → P.StepProperty S.Axis Bool (λ _ → Bool)
  (λ _ → idEquiv Bool) decide next) (isPropDiscrete _≟_ decide) (canonical next free period)
