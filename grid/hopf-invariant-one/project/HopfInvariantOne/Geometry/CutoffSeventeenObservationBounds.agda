{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CutoffSeventeenObservationBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Rows
import HopfInvariantOne.Geometry.FiniteEMTower as EM

five : (j : Fin 5) → EM.EMCoordinates.degree (Five.At.L 59) j ≤ 76
five (0 , _) = 16 , refl
five (1 , _) = 15 , refl
five (2 , _) = 13 , refl
five (3 , _) = 9 , refl
five (4 , _) = 1 , refl
five (suc (suc (suc (suc (suc n)))) , ())

eight : (j : Fin 8) → EM.EMCoordinates.degree Rows.coordinates j ≤ 75
eight (0 , _) = 15 , refl
eight (1 , _) = 13 , refl
eight (2 , _) = 12 , refl
eight (3 , _) = 9 , refl
eight (4 , _) = 8 , refl
eight (5 , _) = 7 , refl
eight (6 , _) = 1 , refl
eight (suc (suc (suc (suc (suc (suc (suc n)))))) , _) = 0 , refl
