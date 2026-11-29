{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerUniformSpecialization where

-- Coordinate invariance of the whole normalized longitude, followed by
-- the exact input used by the retained selected Euler action.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real; C)
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Panel
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.EulerCircleCoordinates as CircleCoordinate
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input

diagonal : (A : Type₀) (s : S.Susp A) → Panel.SquareAt s
diagonal A = U.Longitude.longitude A A (idEquiv A)

change-coordinates : {A B : Type₀} (e : A ≃ B) (s : S.Susp A)
  → diagonal A s ≡ U.Longitude.longitude A B e s
change-coordinates {B = B} = EquivJ
  (λ A e → (s : S.Susp A) → diagonal A s ≡ U.Longitude.longitude A B e s)
  (λ s → refl)

real-coordinate : Real ≃ Bool
real-coordinate = isoToEquiv (invIso CircleCoordinate.real-coordinate)
module Actual = U.Longitude Real Bool real-coordinate

actual-longitude : (s : C) → Panel.SquareAt s
actual-longitude s = Actual.at-input s (Input.longitude s) (Input.longitude-read s)

actual-coordinate : (s : C) → diagonal Real s ≡ actual-longitude s
actual-coordinate s = change-coordinates real-coordinate s
  ∙ Actual.input-independent s (Actual.input s) (Input.longitude s)
      (Actual.input-read s) (Input.longitude-read s)

actual-input : (s : C) → actual-longitude s
  ≡ Actual.at-input s (Input.longitude s) (Input.longitude-read s)
actual-input s = refl
