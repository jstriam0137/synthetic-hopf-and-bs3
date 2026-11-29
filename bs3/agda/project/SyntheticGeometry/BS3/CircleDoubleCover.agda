{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.CircleDoubleCover where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; false; true; not; notnot)
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration using (fiberEquiv)
open import Cubical.HITs.S1.Base
import SyntheticGeometry.BS3.Cellular.CircleFlattening as F
open import SyntheticGeometry.BS3.Cellular.FiberCoordinates using (coordinate-fiber)

swap : Bool ≃ Bool
swap = isoToEquiv (iso not not notnot notnot)
module Covering = F.Flattening Bool swap
open Covering using (Torus; point; turn; Cover; Total)

collapse : Torus → S¹
collapse (point false) = base
collapse (point true) = base
collapse (turn false i) = base
collapse (turn true i) = loop i
perimeter : S¹ → Torus
perimeter base = point false
perimeter (loop i) = (turn false ∙ turn true) i

collapse-perimeter : (z : S¹) → collapse (perimeter z) ≡ z
collapse-perimeter base = refl
collapse-perimeter (loop i) j =
  (cong-∙ collapse (turn false) (turn true) ∙ sym (lUnit loop)) j i
perimeter-collapse : (z : Torus) → perimeter (collapse z) ≡ z
perimeter-collapse (point false) = refl
perimeter-collapse (point true) = turn false
perimeter-collapse (turn false i) j = turn false (i ∧ j)
perimeter-collapse (turn true i) j = compPath-filler' (turn false) (turn true) (~ j) i

torus-circle : Torus ≃ S¹
torus-circle = isoToEquiv (iso collapse perimeter collapse-perimeter perimeter-collapse)
total-circle : S¹ ≃ Total
total-circle = compEquiv (invEquiv torus-circle) Covering.equivalence

double : S¹ → S¹
double base = base
double (loop i) = (loop ∙ loop) i

projection-is-double : (z : S¹) → fst (fst total-circle z) ≡ double z
projection-is-double base = refl
projection-is-double (loop i) j = cong-∙ (fst ∘ Covering.forward) (turn false) (turn true) j i

abstract
  double-fiber : fiber double base ≃ Bool
  double-fiber = compEquiv
    (coordinate-fiber double fst total-circle (idEquiv S¹) (λ z → sym (projection-is-double z)) base)
    (fiberEquiv Cover base)
