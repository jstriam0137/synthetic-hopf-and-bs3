{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.OtherAxes where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (other-equiv)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.TwoPointLabels
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates hiding (shape)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W

normalized : {A : Type} → A ≃ S.Axis → (i : A) → S.OtherAxis A i ≃ Bool
normalized = EquivJ (λ A e → (i : A) → S.OtherAxis A i ≃ Bool) (λ i → invEquiv (other-equiv i))
shape : {A : Type} → PT.∥ A ≃ S.Axis ∥₁ → (i : A) → PT.∥ S.OtherAxis A i ≃ Bool ∥₁
shape h i = PT.map (λ e → normalized e i) h

module Marked (U : Base) (i : Axes U) where
  Others : Type
  Others = S.OtherAxis (Axes U) i
  bar : Others → Others
  bar = W.Marked.complement U i
  pair : (j : Others) → Bool ≃ Others
  pair j = pair-equiv (shape (torsor-shape U) i) j (bar j) (W.Marked.complement-apart U i j)
  abstract
    complement-exhaust : (j k : Others) → ¬ (k ≡ j) → k ≡ bar j
    complement-exhaust j k ne = cong fst
      (isContr→isProp (Two.others-contractible (shape (torsor-shape U) i) j)
        (k , (λ p → ne (sym p)))
        (bar j , (λ p → W.Marked.complement-apart U i j (sym p))))
