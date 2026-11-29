{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisOrientationBits where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; notnot; if_then_else_; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (isProp¬)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as DI
import SyntheticGeometry.BS3.Cellular.PolygonWalk as Walk
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
import SyntheticGeometry.BS3.Octahedral.PolygonOrientationFinite as F
import SyntheticGeometry.BS3.Octahedral.OtherAxes as Other
open import SyntheticGeometry.BS3.Octahedral.SignCoordinates
open import SyntheticGeometry.BS3.Octahedral.Action using (Axis; Vertex; antipode)
open import SyntheticGeometry.BS3.Octahedral.Rotations using (positive-frame)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (others-inhabited)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

bool-sections : {ℓ : Level} (B : Bool → Type ℓ) → ((b : Bool) → B b) ≃ (B false × B true)
bool-sections B = isoToEquiv (iso (λ f → f false , f true)
  (λ { (x , y) false → x ; (x , y) true → y }) (λ _ → refl)
  (λ f → funExt λ { false → refl ; true → refl }))

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  module Model = Cells.Model (Axes U) (Signs U) i
  open Model public using (Corner; Side; Dart; Node)
  Others : Type
  Others = S.OtherAxis (Axes U) i
  L : Others → Type
  L j = Signs U (fst j)
  bar : Others → Others
  bar = W.Marked.complement U i
  orientation : Vertices U → Vertices U → Vertices U → Bool
  orientation = W.Marked.Frame.orientation U
  flag-bit : Dart → Bool
  flag-bit (u , j) = orientation (fst s) (fst (u j)) (fst (u (bar j)))
  corner-of : Dart → Corner
  corner-of (u , j) = j , u j

  axes-distinct : (t : T.carrier U) (j : Others)
    → F.distinct (fst i t) (fst (fst j) t) (fst (fst (bar j)) t) ≡ true
  axes-distinct t j = F.distinct-spec _ _ _ (W.Marked.axis-apart U i j t)
    (W.Marked.axis-apart U i (bar j) t)
    (λ p → W.Marked.complement-apart U i j
      (Σ≡Prop (λ _ → isProp¬ _) (invEq (congEquiv (W.axis-chart U t)) (sym p))))

  frame-distinct : (t : T.carrier U) (j : Others) (a : L j) (b : L (bar j))
    → F.distinct (fst (fst (fst s) t)) (fst (fst (fst a) t)) (fst (fst (fst b) t)) ≡ true
  frame-distinct t j a b = cong₃ F.distinct
    (coordinate-axis U t s) (coordinate-axis U t a) (coordinate-axis U t b) ∙ axes-distinct t j

  third-bit : (j : Others) → L j → L (bar j) → Bool
  third-bit j a b = orientation (fst s) (fst a) (fst b)

  abstract
    third-bit-is-equiv : (j : Others) (a : L j) → isEquiv (third-bit j a)
    third-bit-is-equiv j a = PT.rec (isPropIsEquiv (third-bit j a)) at (W.Facts.inhabited U)
      where
      at : (t : T.carrier U) → isEquiv (third-bit j a)
      at t = subst isEquiv (funExt agree) (snd composite)
        where
        pole first : Vertex
        pole = fst (fst s) t
        first = fst (fst a) t
        last-axis : Axis
        last-axis = fst (fst (bar j)) t
        phase : Bool → Bool
        phase b = positive-frame pole first (last-axis , b)
        distinct : F.distinct (fst pole) (fst first) last-axis ≡ true
        distinct = cong₂ (λ x y → F.distinct x y last-axis)
          (coordinate-axis U t s) (coordinate-axis U t a) ∙ axes-distinct t j
        flip : (b : Bool) → phase (not b) ≡ not (phase b)
        flip b = F.orientation-reversed pole first (last-axis , b)
          ∙ cong (λ q → if q then not (phase b) else false) distinct
        phase-equiv : Bool ≃ Bool
        phase-equiv = phase , F.bit-equiv phase flip
        composite : L (bar j) ≃ Bool
        composite = compEquiv (sign-chart U t (fst (bar j))) phase-equiv
        agree : (b : L (bar j)) → fst composite b ≡ third-bit j a b
        agree b = cong (λ k → positive-frame pole first (k , snd (fst (fst b) t)))
            (sym (coordinate-axis U t b))
          ∙ W.Marked.Frame.orientation-at U (fst s) (fst a) (fst b) t

  third-bit-equiv : (j : Others) (a : L j) → L (bar j) ≃ Bool
  third-bit-equiv j a = third-bit j a , third-bit-is-equiv j a

