{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnFinite where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; _≟_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr; map; ⊎-equiv)
open import Cubical.Relation.Nullary using (isProp¬; ¬_)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates
import SyntheticGeometry.BS3.Octahedral.DiagonalHexagon as H
import SyntheticGeometry.BS3.Octahedral.DiagonalOrientationFinite as F
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as O
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as R
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnProperty as P
import SyntheticGeometry.BS3.Octahedral.ThreeCycle as T
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as D
import SyntheticGeometry.BS3.Cellular.PolygonWalk as Walk

node-equivalence : H.NodeLabel ≃ H.Actual.Node
node-equivalence = ⊎-equiv F.corner-equivalence F.face-equivalence
flip-label : H.NodeLabel → H.NodeLabel
flip-label (inl (m , b)) = inl (m , not b)
flip-label (inr (m , b)) = inr (m , not b)

choose-not : (a b c : Bool) → not (choose a b c) ≡ choose (not a) (not b) c
choose-not a b false = refl
choose-not a b true = refl

module Reflected (sides : PT.∥ Bool ≃ Bool ∥₁) (signs : (j : S.Axis) → PT.∥ Bool ≃ Bool ∥₁) where
  module Reflection = R.WithSigns S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool) sides signs
  corner-flip : (c : H.CornerLabel) → Reflection.flip-corner (H.corner-to c) ≡ H.corner-to (fst c , not (snd c))
  corner-flip (m , b) = Σ≡Prop (λ _ → isProp¬ _) (cong (m ,_) (funExt λ j →
    Two.flip-bool (Reflection.signs (fst j)) (edge-signs m b (not b) j)
      ∙ choose-not b (not b) (other-index m j)))
  face-flip : (f : H.FaceLabel) → Reflection.flip-face (H.face-to f) ≡ H.face-to (fst f , not (snd f))
  face-flip (S.x₀ , b) = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → Two.flip-bool (Reflection.signs S.x₀) b ; S.x₁ → Two.flip-bool (Reflection.signs S.x₁) (not b) ; S.x₂ → Two.flip-bool (Reflection.signs S.x₂) (not b) })
  face-flip (S.x₁ , b) = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → Two.flip-bool (Reflection.signs S.x₀) (not b) ; S.x₁ → Two.flip-bool (Reflection.signs S.x₁) b ; S.x₂ → Two.flip-bool (Reflection.signs S.x₂) (not b) })
  face-flip (S.x₂ , b) = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → Two.flip-bool (Reflection.signs S.x₀) (not b) ; S.x₁ → Two.flip-bool (Reflection.signs S.x₁) (not b) ; S.x₂ → Two.flip-bool (Reflection.signs S.x₂) b })
  node-flip : (x : H.NodeLabel) → Reflection.flip-node (fst node-equivalence x) ≡ fst node-equivalence (flip-label x)
  node-flip (inl c) = cong inl (corner-flip c)
  node-flip (inr f) = cong inr (face-flip f)

module Steps (next : S.Axis → S.Axis)
  (ci : isEquiv (F.Actual.corner-map next)) (fi : isEquiv (F.Actual.face-map next))
  (dc : H.CornerLabel × Bool → H.DartLabel) (df : H.FaceLabel × Bool → H.DartLabel)
  (sc : (x : H.CornerLabel × Bool) → F.corner-map next (dc x) ≡ x)
  (sf : (x : H.FaceLabel × Bool) → F.face-map next (df x) ≡ x) where
  module Actual = F.Actual next
  module Directed = D.Oriented Actual.Corner Actual.Face Actual.Dart Actual.corner Actual.face Actual.bit ci fi
  finite-next : H.NodeLabel → H.NodeLabel
  finite-next (inl c) = inr (fst (dc (c , true)))
  finite-next (inr f) = inl (F.corner-label (df (f , false)))
  corner-target : (c : H.CornerLabel) → Actual.corner-map (H.dart-to (dc (c , true))) ≡ (H.corner-to c , true)
  corner-target c = F.corner-natural next (dc (c , true)) ∙ cong (fst F.corner-product) (sc (c , true))
  face-target : (f : H.FaceLabel) → Actual.face-map (H.dart-to (df (f , false))) ≡ (H.face-to f , false)
  face-target f = F.face-natural next (df (f , false)) ∙ cong (fst F.face-product) (sf (f , false))
  corner-out : (c : H.CornerLabel) → Directed.outgoing (inl (H.corner-to c)) ≡ H.dart-to (dc (c , true))
  corner-out c = cong (invEq Directed.corner-bit) (sym (corner-target c))
    ∙ retEq Directed.corner-bit (H.dart-to (dc (c , true)))
  face-out : (f : H.FaceLabel) → Directed.outgoing (inr (H.face-to f)) ≡ H.dart-to (df (f , false))
  face-out f = cong (invEq Directed.side-bit) (sym (face-target f))
    ∙ retEq Directed.side-bit (H.dart-to (df (f , false)))
  step-beta : (x : H.NodeLabel)
    → Directed.next (fst node-equivalence x) ≡ fst node-equivalence (finite-next x)
  step-beta (inl c) = cong (λ d → inr {A = Actual.Corner} (Actual.face d)) (corner-out c)
    ∙ cong inr (cong fst (F.face-natural next (dc (c , true))))
  step-beta (inr f) = cong (λ d → inl {B = Actual.Face} (Actual.corner d)) (face-out f)
    ∙ cong inl (cong fst (F.corner-natural next (df (f , false))))
  iterate-beta : (n : ℕ) (x : H.NodeLabel)
    → P.iterate Directed.next n (fst node-equivalence x) ≡ fst node-equivalence (P.iterate finite-next n x)
  iterate-beta zero x = refl
  iterate-beta (suc n) x = cong (P.iterate Directed.next n) (step-beta x)
    ∙ iterate-beta n (finite-next x)

  module Finish (sides : PT.∥ Bool ≃ Bool ∥₁) (signs : (j : S.Axis) → PT.∥ Bool ≃ Bool ∥₁)
    (finite-half : (x : H.NodeLabel) → P.iterate finite-next 6 x ≡ flip-label x) where
    module Reflection = Reflected sides signs
    on-labels : (x : H.NodeLabel)
      → P.iterate Directed.next 6 (fst node-equivalence x)
        ≡ Reflection.Reflection.flip-node (fst node-equivalence x)
    on-labels x = iterate-beta 6 x ∙ cong (fst node-equivalence) (finite-half x) ∙ sym (Reflection.node-flip x)
    module Extend = Walk.DependentEquivalence (λ x → P.iterate Directed.next 6 x ≡ Reflection.Reflection.flip-node x)
    half : (x : H.Actual.Node) → P.iterate Directed.next 6 x ≡ Reflection.Reflection.flip-node x
    half = Extend.induction node-equivalence on-labels

module Cycle (ci : isEquiv (F.Actual.corner-map T.cycle)) (fi : isEquiv (F.Actual.face-map T.cycle)) where
  module Proof = Steps T.cycle ci fi F.cycle-corner-inverse F.cycle-face-inverse F.cycle-corner-section F.cycle-face-section
  finite-half : (x : H.NodeLabel) → P.iterate Proof.finite-next 6 x ≡ flip-label x
  finite-half (inl (S.x₀ , false)) = refl
  finite-half (inl (S.x₀ , true)) = refl
  finite-half (inl (S.x₁ , false)) = refl
  finite-half (inl (S.x₁ , true)) = refl
  finite-half (inl (S.x₂ , false)) = refl
  finite-half (inl (S.x₂ , true)) = refl
  finite-half (inr (S.x₀ , false)) = refl
  finite-half (inr (S.x₀ , true)) = refl
  finite-half (inr (S.x₁ , false)) = refl
  finite-half (inr (S.x₁ , true)) = refl
  finite-half (inr (S.x₂ , false)) = refl
  finite-half (inr (S.x₂ , true)) = refl
  half : (sides : PT.∥ Bool ≃ Bool ∥₁) (signs : (j : S.Axis) → PT.∥ Bool ≃ Bool ∥₁) (x : H.Actual.Node) → P.iterate Proof.Directed.next 6 x ≡ Reflected.Reflection.flip-node sides signs x
  half sides signs = Proof.Finish.half sides signs finite-half

module Reverse (ci : isEquiv (F.Actual.corner-map T.reverse)) (fi : isEquiv (F.Actual.face-map T.reverse)) where
  module Proof = Steps T.reverse ci fi F.reverse-corner-inverse F.reverse-face-inverse F.reverse-corner-section F.reverse-face-section
  finite-half : (x : H.NodeLabel) → P.iterate Proof.finite-next 6 x ≡ flip-label x
  finite-half (inl (S.x₀ , false)) = refl
  finite-half (inl (S.x₀ , true)) = refl
  finite-half (inl (S.x₁ , false)) = refl
  finite-half (inl (S.x₁ , true)) = refl
  finite-half (inl (S.x₂ , false)) = refl
  finite-half (inl (S.x₂ , true)) = refl
  finite-half (inr (S.x₀ , false)) = refl
  finite-half (inr (S.x₀ , true)) = refl
  finite-half (inr (S.x₁ , false)) = refl
  finite-half (inr (S.x₁ , true)) = refl
  finite-half (inr (S.x₂ , false)) = refl
  finite-half (inr (S.x₂ , true)) = refl
  half : (sides : PT.∥ Bool ≃ Bool ∥₁) (signs : (j : S.Axis) → PT.∥ Bool ≃ Bool ∥₁) (x : H.Actual.Node) → P.iterate Proof.Directed.next 6 x ≡ Reflected.Reflection.flip-node sides signs x
  half sides signs = Proof.Finish.half sides signs finite-half

NextProperty : (sides : PT.∥ Bool ≃ Bool ∥₁) (signs : (j : S.Axis) → PT.∥ Bool ≃ Bool ∥₁) (next : S.Axis → S.Axis) → Type
NextProperty sides signs next = (ci : isEquiv (F.Actual.corner-map next)) (fi : isEquiv (F.Actual.face-map next))
  (x : H.Actual.Node) → P.iterate (P.Incidence.Directed.next S.Axis Bool (λ _ → Bool)
    (λ _ → idEquiv Bool) _≟_ next ci fi) 6 x ≡ Reflected.Reflection.flip-node sides signs x
canonical : (sides : PT.∥ Bool ≃ Bool ∥₁) (signs : (j : S.Axis) → PT.∥ Bool ≃ Bool ∥₁) (next : S.Axis → S.Axis)
  → ((j : S.Axis) → ¬ (next j ≡ j)) → ((j : S.Axis) → next (next (next j)) ≡ j) → NextProperty sides signs next
canonical sides signs next free period with T.classify next free period
... | inl p = subst (NextProperty sides signs) (sym p) (λ ci fi → Cycle.half ci fi sides signs)
... | inr p = subst (NextProperty sides signs) (sym p) (λ ci fi → Reverse.half ci fi sides signs)

standard : P.Property S.Axis Bool (λ _ → Bool) (λ _ → idEquiv Bool)
standard setA sides signs decide next free period = subst (λ decide →
    (ci : isEquiv (O.Mixed.corner-map S.Axis Bool (λ _ → Bool) (λ _ b → b) decide next))
    (fi : isEquiv (O.Mixed.face-map S.Axis Bool (λ _ → Bool) (λ _ b → b) decide next))
    (x : H.Actual.Node) → P.iterate (P.Incidence.Directed.next S.Axis Bool (λ _ → Bool)
      (λ _ → idEquiv Bool) decide next ci fi) 6 x ≡ Reflected.Reflection.flip-node sides signs x)
  (isPropDiscrete _≟_ decide) (canonical sides signs next free period)
