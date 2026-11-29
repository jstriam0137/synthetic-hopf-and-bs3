{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalPoles where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; _and_; isSetBool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits

open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals

Faces : Base → Type
Faces = T.Coordinates oriented-act

forget : (U : Base) → Faces U → Diagonals U
forget = T.map-coordinates {actA = oriented-act} {actB = diagonal-act} fst (λ _ _ → refl)

Poles : (U : Base) → Diagonals U → Type
Poles U = fiber (forget U)

selected : (U : Base) (d : Diagonals U) (v : Vertices U) → Poles U d
selected U d v =
  ((λ t → choose (fst d t) (fst v t)) , λ r t →
    cong₂ choose (snd d r t) (snd v r t) ∙ choose-equivariant r (fst d t) (fst v t)) ,
  Σ≡Prop (λ f → isPropΠ2 λ r t → isSet× isSetBool isSetBool _ _) refl

private
  module PoleFibres = T.CoordinateFibers
    (isSet× (isSet× isSetBool isSetBool) isSetBool) (isSet× isSetBool isSetBool)
    oriented-act diagonal-act oriented-unit diagonal-unit oriented-product diagonal-product
    fst (λ _ _ → refl)

  module SignFibres = T.CoordinateFibers
    (isSet× (isSetFin {m = 3}) isSetBool) (isSetFin {m = 3})
    act act-axis (λ _ → refl) (λ _ → refl) action-product rotation-axis-product
    fst action-projects

constant-fiber-equiv : {ℓA ℓB : Level} {A : Type ℓA} (B : Type ℓB) (x : A)
  → fiber (fst {A = A} {B = λ _ → B}) x ≃ B
constant-fiber-equiv B x = isoToEquiv (iso
  (λ { ((a , b) , p) → b }) (λ b → (x , b) , refl) (λ _ → refl)
  (λ { ((a , b) , p) i → (p (~ i) , b) , λ j → p (~ i ∨ j) }))

pole-evaluation : (d : Diagonals origin) → Poles origin d → Bool
pole-evaluation d z = snd (T.evaluate {act = oriented-act} (fst z))

sign-evaluation : (i : Axes origin) → Signs origin i → Bool
sign-evaluation i z = snd (T.evaluate {act = act} (fst z))

abstract
  pole-evaluation-is-equiv : (d : Diagonals origin) → isEquiv (pole-evaluation d)
  pole-evaluation-is-equiv d = snd (compEquiv (PoleFibres.coordinate-fiber-equiv d)
    (constant-fiber-equiv Bool (fst diagonals-at-origin d)))

  sign-evaluation-is-equiv : (i : Axes origin) → isEquiv (sign-evaluation i)
  sign-evaluation-is-equiv i = snd (compEquiv (SignFibres.coordinate-fiber-equiv i)
    (constant-fiber-equiv Bool (fst axes-at-origin i)))

pole-chart : (d : Diagonals origin) → Poles origin d ≃ Bool
pole-chart d = pole-evaluation d , pole-evaluation-is-equiv d

sign-chart : (i : Axes origin) → Signs origin i ≃ Bool
sign-chart i = sign-evaluation i , sign-evaluation-is-equiv i

poles-locally : (U : Base) (d : Diagonals U) → PT.∥ Poles U d ≃ Bool ∥₁
poles-locally U = PT.rec (isPropΠ λ _ → PT.squash₁)
  (λ p → subst (λ U → (d : Diagonals U) → PT.∥ Poles U d ≃ Bool ∥₁) p
    (λ d → PT.∣ pole-chart d ∣₁)) (T.path-from-origin U)

side-at : (U : Base) (d : Diagonals U) (i : Axes U) → Signs U i → Poles U d
side-at U d i v = selected U d (fst v)

bool-permutation-involution : (b t : Bool) → bool-eqb (bool-eqb t b) b ≡ t
bool-permutation-involution true true = refl
bool-permutation-involution true false = refl
bool-permutation-involution false true = refl
bool-permutation-involution false false = refl

bool-permutation : Bool → Bool ≃ Bool
bool-permutation b = isoToEquiv (iso (λ t → bool-eqb t b) (λ t → bool-eqb t b)
  (bool-permutation-involution b) (bool-permutation-involution b))

origin-side-coordinates : (d : Diagonals origin) (i : Axes origin) (v : Signs origin i)
  → fst (pole-chart d) (side-at origin d i v)
    ≡ bool-eqb (fst (sign-chart i) v) (positive (fst diagonals-at-origin d) (fst axes-at-origin i))
origin-side-coordinates d i (v , p) =
  cong (λ j → bool-eqb (snd (T.evaluate {act = act} v)) (positive (fst diagonals-at-origin d) j))
    (cong (T.evaluate {act = act-axis}) p)

