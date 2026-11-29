{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalOrientationFinite where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; _≟_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (Discrete; ¬_; isProp¬)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates
import SyntheticGeometry.BS3.Octahedral.DiagonalHexagon as H
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as O
import SyntheticGeometry.BS3.Octahedral.ThreeCycle as C
open import SyntheticGeometry.BS3.Cellular.EquivalenceNormalForm

module Actual (next : S.Axis → S.Axis) = O.Mixed S.Axis Bool (λ _ → Bool) (λ _ b → b) _≟_ next

corner-label : H.DartLabel → H.CornerLabel
corner-label ((S.x₀ , false) , false) = (S.x₁ , false)
corner-label ((S.x₀ , false) , true) = (S.x₂ , false)
corner-label ((S.x₀ , true) , false) = (S.x₁ , true)
corner-label ((S.x₀ , true) , true) = (S.x₂ , true)
corner-label ((S.x₁ , false) , false) = (S.x₀ , false)
corner-label ((S.x₁ , false) , true) = (S.x₂ , true)
corner-label ((S.x₁ , true) , false) = (S.x₀ , true)
corner-label ((S.x₁ , true) , true) = (S.x₂ , false)
corner-label ((S.x₂ , false) , false) = (S.x₀ , true)
corner-label ((S.x₂ , false) , true) = (S.x₁ , true)
corner-label ((S.x₂ , true) , false) = (S.x₀ , false)
corner-label ((S.x₂ , true) , true) = (S.x₁ , false)

finite-bit : (S.Axis → S.Axis) → H.DartLabel → Bool
finite-bit next d = Actual.bit next (H.dart-to d)
corner-map : (S.Axis → S.Axis) → H.DartLabel → H.CornerLabel × Bool
corner-map next d = corner-label d , finite-bit next d
face-map : (S.Axis → S.Axis) → H.DartLabel → H.FaceLabel × Bool
face-map next d = fst d , finite-bit next d

corner-equivalence : H.CornerLabel ≃ H.Actual.Corner
corner-equivalence = isoToEquiv (iso H.corner-to H.corner-from H.corner-retraction H.corner-section)
face-equivalence : H.FaceLabel ≃ H.Actual.Face
face-equivalence = isoToEquiv (iso H.face-to H.face-from H.face-retraction H.face-section)
dart-equivalence : H.DartLabel ≃ H.Actual.Dart
dart-equivalence = isoToEquiv (iso H.dart-to H.dart-from H.dart-section H.dart-retraction)
corner-product : (H.CornerLabel × Bool) ≃ (H.Actual.Corner × Bool)
corner-product = Σ-cong-equiv-fst {B = λ _ → Bool} corner-equivalence
face-product : (H.FaceLabel × Bool) ≃ (H.Actual.Face × Bool)
face-product = Σ-cong-equiv-fst {B = λ _ → Bool} face-equivalence

corner-natural : (next : S.Axis → S.Axis) (d : H.DartLabel)
  → Actual.corner-map next (H.dart-to d) ≡ fst corner-product (corner-map next d)
corner-natural next ((S.x₀ , false) , false) = cong (_, finite-bit next ((S.x₀ , false) , false))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face false true true) (fst j)) i)))
corner-natural next ((S.x₀ , false) , true) = cong (_, finite-bit next ((S.x₀ , false) , true))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face false true true) (fst j)) i)))
corner-natural next ((S.x₀ , true) , false) = cong (_, finite-bit next ((S.x₀ , true) , false))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face true false false) (fst j)) i)))
corner-natural next ((S.x₀ , true) , true) = cong (_, finite-bit next ((S.x₀ , true) , true))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face true false false) (fst j)) i)))
corner-natural next ((S.x₁ , false) , false) = cong (_, finite-bit next ((S.x₁ , false) , false))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face true false true) (fst j)) i)))
corner-natural next ((S.x₁ , false) , true) = cong (_, finite-bit next ((S.x₁ , false) , true))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face true false true) (fst j)) i)))
corner-natural next ((S.x₁ , true) , false) = cong (_, finite-bit next ((S.x₁ , true) , false))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face false true false) (fst j)) i)))
corner-natural next ((S.x₁ , true) , true) = cong (_, finite-bit next ((S.x₁ , true) , true))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face false true false) (fst j)) i)))
corner-natural next ((S.x₂ , false) , false) = cong (_, finite-bit next ((S.x₂ , false) , false))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face true true false) (fst j)) i)))
corner-natural next ((S.x₂ , false) , true) = cong (_, finite-bit next ((S.x₂ , false) , true))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face true true false) (fst j)) i)))
corner-natural next ((S.x₂ , true) , false) = cong (_, finite-bit next ((S.x₂ , true) , false))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face false false true) (fst j)) i)))
corner-natural next ((S.x₂ , true) , true) = cong (_, finite-bit next ((S.x₂ , true) , true))
  (sym (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face false false true) (fst j)) i)))

face-natural : (next : S.Axis → S.Axis) (d : H.DartLabel)
  → Actual.face-map next (H.dart-to d) ≡ fst face-product (face-map next d)
face-natural next ((S.x₀ , false) , false) = cong (_, finite-bit next ((S.x₀ , false) , false)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₀ , false) , true) = cong (_, finite-bit next ((S.x₀ , false) , true)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₀ , true) , false) = cong (_, finite-bit next ((S.x₀ , true) , false)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₀ , true) , true) = cong (_, finite-bit next ((S.x₀ , true) , true)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₁ , false) , false) = cong (_, finite-bit next ((S.x₁ , false) , false)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₁ , false) , true) = cong (_, finite-bit next ((S.x₁ , false) , true)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₁ , true) , false) = cong (_, finite-bit next ((S.x₁ , true) , false)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₁ , true) , true) = cong (_, finite-bit next ((S.x₁ , true) , true)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₂ , false) , false) = cong (_, finite-bit next ((S.x₂ , false) , false)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₂ , false) , true) = cong (_, finite-bit next ((S.x₂ , false) , true)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₂ , true) , false) = cong (_, finite-bit next ((S.x₂ , true) , false)) (Σ≡Prop (λ _ → isProp¬ _) refl)
face-natural next ((S.x₂ , true) , true) = cong (_, finite-bit next ((S.x₂ , true) , true)) (Σ≡Prop (λ _ → isProp¬ _) refl)

cycle-corner-inverse : H.CornerLabel × Bool → H.DartLabel
cycle-corner-inverse ((S.x₁ , false) , true) = ((S.x₀ , false) , false)
cycle-corner-inverse ((S.x₂ , false) , false) = ((S.x₀ , false) , true)
cycle-corner-inverse ((S.x₁ , true) , true) = ((S.x₀ , true) , false)
cycle-corner-inverse ((S.x₂ , true) , false) = ((S.x₀ , true) , true)
cycle-corner-inverse ((S.x₀ , false) , false) = ((S.x₁ , false) , false)
cycle-corner-inverse ((S.x₂ , true) , true) = ((S.x₁ , false) , true)
cycle-corner-inverse ((S.x₀ , true) , false) = ((S.x₁ , true) , false)
cycle-corner-inverse ((S.x₂ , false) , true) = ((S.x₁ , true) , true)
cycle-corner-inverse ((S.x₀ , true) , true) = ((S.x₂ , false) , false)
cycle-corner-inverse ((S.x₁ , true) , false) = ((S.x₂ , false) , true)
cycle-corner-inverse ((S.x₀ , false) , true) = ((S.x₂ , true) , false)
cycle-corner-inverse ((S.x₁ , false) , false) = ((S.x₂ , true) , true)

cycle-corner-section : (x : H.CornerLabel × Bool) → corner-map C.cycle (cycle-corner-inverse x) ≡ x
cycle-corner-section ((S.x₁ , false) , true) = refl
cycle-corner-section ((S.x₂ , false) , false) = refl
cycle-corner-section ((S.x₁ , true) , true) = refl
cycle-corner-section ((S.x₂ , true) , false) = refl
cycle-corner-section ((S.x₀ , false) , false) = refl
cycle-corner-section ((S.x₂ , true) , true) = refl
cycle-corner-section ((S.x₀ , true) , false) = refl
cycle-corner-section ((S.x₂ , false) , true) = refl
cycle-corner-section ((S.x₀ , true) , true) = refl
cycle-corner-section ((S.x₁ , true) , false) = refl
cycle-corner-section ((S.x₀ , false) , true) = refl
cycle-corner-section ((S.x₁ , false) , false) = refl

cycle-corner-retraction : (d : H.DartLabel) → cycle-corner-inverse (corner-map C.cycle d) ≡ d
cycle-corner-retraction ((S.x₀ , false) , false) = refl
cycle-corner-retraction ((S.x₀ , false) , true) = refl
cycle-corner-retraction ((S.x₀ , true) , false) = refl
cycle-corner-retraction ((S.x₀ , true) , true) = refl
cycle-corner-retraction ((S.x₁ , false) , false) = refl
cycle-corner-retraction ((S.x₁ , false) , true) = refl
cycle-corner-retraction ((S.x₁ , true) , false) = refl
cycle-corner-retraction ((S.x₁ , true) , true) = refl
cycle-corner-retraction ((S.x₂ , false) , false) = refl
cycle-corner-retraction ((S.x₂ , false) , true) = refl
cycle-corner-retraction ((S.x₂ , true) , false) = refl
cycle-corner-retraction ((S.x₂ , true) , true) = refl

cycle-corner-is-equiv : isEquiv (corner-map C.cycle)
cycle-corner-is-equiv = snd (isoToEquiv (iso (corner-map C.cycle) cycle-corner-inverse cycle-corner-section cycle-corner-retraction))

cycle-face-inverse : H.FaceLabel × Bool → H.DartLabel
cycle-face-inverse ((S.x₀ , false) , true) = ((S.x₀ , false) , false)
cycle-face-inverse ((S.x₀ , false) , false) = ((S.x₀ , false) , true)
cycle-face-inverse ((S.x₀ , true) , true) = ((S.x₀ , true) , false)
cycle-face-inverse ((S.x₀ , true) , false) = ((S.x₀ , true) , true)
cycle-face-inverse ((S.x₁ , false) , false) = ((S.x₁ , false) , false)
cycle-face-inverse ((S.x₁ , false) , true) = ((S.x₁ , false) , true)
cycle-face-inverse ((S.x₁ , true) , false) = ((S.x₁ , true) , false)
cycle-face-inverse ((S.x₁ , true) , true) = ((S.x₁ , true) , true)
cycle-face-inverse ((S.x₂ , false) , true) = ((S.x₂ , false) , false)
cycle-face-inverse ((S.x₂ , false) , false) = ((S.x₂ , false) , true)
cycle-face-inverse ((S.x₂ , true) , true) = ((S.x₂ , true) , false)
cycle-face-inverse ((S.x₂ , true) , false) = ((S.x₂ , true) , true)

cycle-face-section : (x : H.FaceLabel × Bool) → face-map C.cycle (cycle-face-inverse x) ≡ x
cycle-face-section ((S.x₀ , false) , true) = refl
cycle-face-section ((S.x₀ , false) , false) = refl
cycle-face-section ((S.x₀ , true) , true) = refl
cycle-face-section ((S.x₀ , true) , false) = refl
cycle-face-section ((S.x₁ , false) , false) = refl
cycle-face-section ((S.x₁ , false) , true) = refl
cycle-face-section ((S.x₁ , true) , false) = refl
cycle-face-section ((S.x₁ , true) , true) = refl
cycle-face-section ((S.x₂ , false) , true) = refl
cycle-face-section ((S.x₂ , false) , false) = refl
cycle-face-section ((S.x₂ , true) , true) = refl
cycle-face-section ((S.x₂ , true) , false) = refl

cycle-face-retraction : (d : H.DartLabel) → cycle-face-inverse (face-map C.cycle d) ≡ d
cycle-face-retraction ((S.x₀ , false) , false) = refl
cycle-face-retraction ((S.x₀ , false) , true) = refl
cycle-face-retraction ((S.x₀ , true) , false) = refl
cycle-face-retraction ((S.x₀ , true) , true) = refl
cycle-face-retraction ((S.x₁ , false) , false) = refl
cycle-face-retraction ((S.x₁ , false) , true) = refl
cycle-face-retraction ((S.x₁ , true) , false) = refl
cycle-face-retraction ((S.x₁ , true) , true) = refl
cycle-face-retraction ((S.x₂ , false) , false) = refl
cycle-face-retraction ((S.x₂ , false) , true) = refl
cycle-face-retraction ((S.x₂ , true) , false) = refl
cycle-face-retraction ((S.x₂ , true) , true) = refl

cycle-face-is-equiv : isEquiv (face-map C.cycle)
cycle-face-is-equiv = snd (isoToEquiv (iso (face-map C.cycle) cycle-face-inverse cycle-face-section cycle-face-retraction))

reverse-corner-inverse : H.CornerLabel × Bool → H.DartLabel
reverse-corner-inverse ((S.x₁ , false) , false) = ((S.x₀ , false) , false)
reverse-corner-inverse ((S.x₂ , false) , true) = ((S.x₀ , false) , true)
reverse-corner-inverse ((S.x₁ , true) , false) = ((S.x₀ , true) , false)
reverse-corner-inverse ((S.x₂ , true) , true) = ((S.x₀ , true) , true)
reverse-corner-inverse ((S.x₀ , false) , true) = ((S.x₁ , false) , false)
reverse-corner-inverse ((S.x₂ , true) , false) = ((S.x₁ , false) , true)
reverse-corner-inverse ((S.x₀ , true) , true) = ((S.x₁ , true) , false)
reverse-corner-inverse ((S.x₂ , false) , false) = ((S.x₁ , true) , true)
reverse-corner-inverse ((S.x₀ , true) , false) = ((S.x₂ , false) , false)
reverse-corner-inverse ((S.x₁ , true) , true) = ((S.x₂ , false) , true)
reverse-corner-inverse ((S.x₀ , false) , false) = ((S.x₂ , true) , false)
reverse-corner-inverse ((S.x₁ , false) , true) = ((S.x₂ , true) , true)

reverse-corner-section : (x : H.CornerLabel × Bool) → corner-map C.reverse (reverse-corner-inverse x) ≡ x
reverse-corner-section ((S.x₁ , false) , false) = refl
reverse-corner-section ((S.x₂ , false) , true) = refl
reverse-corner-section ((S.x₁ , true) , false) = refl
reverse-corner-section ((S.x₂ , true) , true) = refl
reverse-corner-section ((S.x₀ , false) , true) = refl
reverse-corner-section ((S.x₂ , true) , false) = refl
reverse-corner-section ((S.x₀ , true) , true) = refl
reverse-corner-section ((S.x₂ , false) , false) = refl
reverse-corner-section ((S.x₀ , true) , false) = refl
reverse-corner-section ((S.x₁ , true) , true) = refl
reverse-corner-section ((S.x₀ , false) , false) = refl
reverse-corner-section ((S.x₁ , false) , true) = refl

reverse-corner-retraction : (d : H.DartLabel) → reverse-corner-inverse (corner-map C.reverse d) ≡ d
reverse-corner-retraction ((S.x₀ , false) , false) = refl
reverse-corner-retraction ((S.x₀ , false) , true) = refl
reverse-corner-retraction ((S.x₀ , true) , false) = refl
reverse-corner-retraction ((S.x₀ , true) , true) = refl
reverse-corner-retraction ((S.x₁ , false) , false) = refl
reverse-corner-retraction ((S.x₁ , false) , true) = refl
reverse-corner-retraction ((S.x₁ , true) , false) = refl
reverse-corner-retraction ((S.x₁ , true) , true) = refl
reverse-corner-retraction ((S.x₂ , false) , false) = refl
reverse-corner-retraction ((S.x₂ , false) , true) = refl
reverse-corner-retraction ((S.x₂ , true) , false) = refl
reverse-corner-retraction ((S.x₂ , true) , true) = refl

reverse-corner-is-equiv : isEquiv (corner-map C.reverse)
reverse-corner-is-equiv = snd (isoToEquiv (iso (corner-map C.reverse) reverse-corner-inverse reverse-corner-section reverse-corner-retraction))

reverse-face-inverse : H.FaceLabel × Bool → H.DartLabel
reverse-face-inverse ((S.x₀ , false) , false) = ((S.x₀ , false) , false)
reverse-face-inverse ((S.x₀ , false) , true) = ((S.x₀ , false) , true)
reverse-face-inverse ((S.x₀ , true) , false) = ((S.x₀ , true) , false)
reverse-face-inverse ((S.x₀ , true) , true) = ((S.x₀ , true) , true)
reverse-face-inverse ((S.x₁ , false) , true) = ((S.x₁ , false) , false)
reverse-face-inverse ((S.x₁ , false) , false) = ((S.x₁ , false) , true)
reverse-face-inverse ((S.x₁ , true) , true) = ((S.x₁ , true) , false)
reverse-face-inverse ((S.x₁ , true) , false) = ((S.x₁ , true) , true)
reverse-face-inverse ((S.x₂ , false) , false) = ((S.x₂ , false) , false)
reverse-face-inverse ((S.x₂ , false) , true) = ((S.x₂ , false) , true)
reverse-face-inverse ((S.x₂ , true) , false) = ((S.x₂ , true) , false)
reverse-face-inverse ((S.x₂ , true) , true) = ((S.x₂ , true) , true)

reverse-face-section : (x : H.FaceLabel × Bool) → face-map C.reverse (reverse-face-inverse x) ≡ x
reverse-face-section ((S.x₀ , false) , false) = refl
reverse-face-section ((S.x₀ , false) , true) = refl
reverse-face-section ((S.x₀ , true) , false) = refl
reverse-face-section ((S.x₀ , true) , true) = refl
reverse-face-section ((S.x₁ , false) , true) = refl
reverse-face-section ((S.x₁ , false) , false) = refl
reverse-face-section ((S.x₁ , true) , true) = refl
reverse-face-section ((S.x₁ , true) , false) = refl
reverse-face-section ((S.x₂ , false) , false) = refl
reverse-face-section ((S.x₂ , false) , true) = refl
reverse-face-section ((S.x₂ , true) , false) = refl
reverse-face-section ((S.x₂ , true) , true) = refl

reverse-face-retraction : (d : H.DartLabel) → reverse-face-inverse (face-map C.reverse d) ≡ d
reverse-face-retraction ((S.x₀ , false) , false) = refl
reverse-face-retraction ((S.x₀ , false) , true) = refl
reverse-face-retraction ((S.x₀ , true) , false) = refl
reverse-face-retraction ((S.x₀ , true) , true) = refl
reverse-face-retraction ((S.x₁ , false) , false) = refl
reverse-face-retraction ((S.x₁ , false) , true) = refl
reverse-face-retraction ((S.x₁ , true) , false) = refl
reverse-face-retraction ((S.x₁ , true) , true) = refl
reverse-face-retraction ((S.x₂ , false) , false) = refl
reverse-face-retraction ((S.x₂ , false) , true) = refl
reverse-face-retraction ((S.x₂ , true) , false) = refl
reverse-face-retraction ((S.x₂ , true) , true) = refl

reverse-face-is-equiv : isEquiv (face-map C.reverse)
reverse-face-is-equiv = snd (isoToEquiv (iso (face-map C.reverse) reverse-face-inverse reverse-face-section reverse-face-retraction))

FiniteProperty : (S.Axis → S.Axis) → Type
FiniteProperty next = isEquiv (corner-map next) × isEquiv (face-map next)
finite-property : (next : S.Axis → S.Axis)
  → ((j : S.Axis) → ¬ (next j ≡ j)) → ((j : S.Axis) → next (next (next j)) ≡ j) → FiniteProperty next
finite-property next free period with C.classify next free period
... | inl p = subst FiniteProperty (sym p) (cycle-corner-is-equiv , cycle-face-is-equiv)
... | inr p = subst FiniteProperty (sym p) (reverse-corner-is-equiv , reverse-face-is-equiv)

canonical : (next : S.Axis → S.Axis)
  → ((j : S.Axis) → ¬ (next j ≡ j)) → ((j : S.Axis) → next (next (next j)) ≡ j)
  → isEquiv (Actual.corner-map next) × isEquiv (Actual.face-map next)
canonical next free period =
  from-normal-form (Actual.corner-map next) dart-equivalence
    (compEquiv (corner-map next , fst finite) corner-product) (corner-natural next)
  , from-normal-form (Actual.face-map next) dart-equivalence
    (compEquiv (face-map next , snd finite) face-product) (face-natural next)
  where
  finite : FiniteProperty next
  finite = finite-property next free period

standard : O.Property S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool)
standard decide next free period = subst (λ decide →
    isEquiv (O.Mixed.corner-map S.Axis Bool (λ _ → Bool) (λ _ b → b) decide next)
    × isEquiv (O.Mixed.face-map S.Axis Bool (λ _ → Bool) (λ _ b → b) decide next))
  (isPropDiscrete _≟_ decide) (canonical next free period)
