{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr; map; isSet⊎)
open import Cubical.Relation.Nullary using (isProp¬)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)

module WithSigns (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (sides : PT.∥ Side ≃ Bool ∥₁) (given-signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  side-of : (j : A) → L j → Side
  side-of j = fst (k j)
  module Model = M.Model A Side L side-of
  signs : (j : A) → PT.∥ L j ≃ Bool ∥₁
  signs = given-signs
  module Pole = Two.Swap Side sides
  module Sign (j : A) = Two.Swap (L j) (signs j)
  rule : (j : A) (v : L j) → side-of j (Sign.flip j v) ≡ Pole.flip (side-of j v)
  rule j = Two.flip-natural (signs j) sides (k j)
  recover : (j : A) (v : L j) → side-of j v ≡ Pole.flip (side-of j (Sign.flip j v))
  recover j v = sym (Pole.involution (side-of j v)) ∙ cong Pole.flip (sym (rule j v))
  flip-edge-signs : (m : A) → ((j : S.OtherAxis A m) → L (fst j)) → (j : S.OtherAxis A m) → L (fst j)
  flip-edge-signs m u j = Sign.flip (fst j) (u j)
  flip-face-signs : ((j : A) → L j) → (j : A) → L j
  flip-face-signs f j = Sign.flip j (f j)
  flip-edge-mixed : (u : S.Incidence.Edge A L)
    → (Model.edge-constant u → ⊥) → Model.edge-constant (fst u , flip-edge-signs (fst u) (snd u)) → ⊥
  flip-edge-mixed (m , u) mixed (s , q) = mixed (Pole.flip s , λ j → recover (fst j) (u j) ∙ cong Pole.flip (q j))
  flip-face-mixed : (f : (j : A) → L j)
    → (Model.face-constant f → ⊥) → Model.face-constant (flip-face-signs f) → ⊥
  flip-face-mixed f mixed (s , q) = mixed (Pole.flip s , λ j → recover j (f j) ∙ cong Pole.flip (q j))
  flip-corner : Model.Corner → Model.Corner
  flip-corner ((m , u) , q) = (m , flip-edge-signs m u) , flip-edge-mixed (m , u) q
  flip-face : Model.Face → Model.Face
  flip-face (f , q) = flip-face-signs f , flip-face-mixed f q
  flip-dart : Model.Dart → Model.Dart
  flip-dart ((f , m) , p , q) = (flip-face-signs f , m)
    , flip-edge-mixed (m , (λ j → f (fst j))) p , flip-face-mixed f q
  flip-node : Model.Node → Model.Node
  flip-node = map flip-corner flip-face

  abstract
    corner-readback : (z : Model.Dart) → flip-corner (Model.corner z) ≡ Model.corner (flip-dart z)
    corner-readback ((f , m) , p , q) = Σ≡Prop (λ _ → isProp¬ _) refl
    face-readback : (z : Model.Dart) → flip-face (Model.face z) ≡ Model.face (flip-dart z)
    face-readback ((f , m) , p , q) = Σ≡Prop (λ _ → isProp¬ _) refl
    corner-twice : (x : Model.Corner) → flip-corner (flip-corner x) ≡ x
    corner-twice ((m , u) , q) = Σ≡Prop (λ _ → isProp¬ _)
      (cong (m ,_) (funExt λ j → Sign.involution (fst j) (u j)))
    face-twice : (x : Model.Face) → flip-face (flip-face x) ≡ x
    face-twice (f , q) = Σ≡Prop (λ _ → isProp¬ _) (funExt λ j → Sign.involution j (f j))
    dart-twice : (x : Model.Dart) → flip-dart (flip-dart x) ≡ x
    dart-twice ((f , m) , p , q) = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _))
      (cong (_, m) (funExt λ j → Sign.involution j (f j)))
  abstract
    corner-is-equiv : isEquiv flip-corner
    corner-is-equiv = isoToIsEquiv (iso flip-corner flip-corner corner-twice corner-twice)
    face-is-equiv : isEquiv flip-face
    face-is-equiv = isoToIsEquiv (iso flip-face flip-face face-twice face-twice)
    dart-is-equiv : isEquiv flip-dart
    dart-is-equiv = isoToIsEquiv (iso flip-dart flip-dart dart-twice dart-twice)
  corner-equivalence : Model.Corner ≃ Model.Corner
  corner-equivalence = flip-corner , corner-is-equiv
  face-equivalence : Model.Face ≃ Model.Face
  face-equivalence = flip-face , face-is-equiv
  dart-equivalence : Model.Dart ≃ Model.Dart
  dart-equivalence = flip-dart , dart-is-equiv

  node-set : isSet A → isSet Model.Node
  node-set setA = isSet⊎
    (isSetΣ (isSetΣ setA (λ m → isSetΠ (λ j → two-set (signs (fst j)))))
      (λ _ → isProp→isSet (isProp¬ _)))
    (isSetΣ (isSetΠ (λ j → two-set (signs j))) (λ _ → isProp→isSet (isProp¬ _)))

module Reflection (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (sides : PT.∥ Side ≃ Bool ∥₁) = WithSigns A Side L k sides
    (λ j → PT.map (compEquiv (k j)) sides)
