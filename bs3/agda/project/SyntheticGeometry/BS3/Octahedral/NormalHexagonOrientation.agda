{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.NormalHexagonOrientation where

-- The actual oriented diagonal normal meets the opposite pole after
-- the retained hexagonal turn.  All eight orientations and three axes
-- are exhaustively checked by the finite reflection theorem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.Action using (Axis)
open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals
import SyntheticGeometry.BS3.Octahedral.FlagNormalFinite as Normal
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as Turns

abstract
  normal-opposite : (p : Oriented) (i : Axis)
    → choose (fst p) (Normal.component (fst p) i (Turns.hex-axis p i))
      ≡ (fst p , not (snd p))
  normal-opposite p i = check-equality
    (product-exhaustion oriented-exhaustion (fin-exhaustion 3))
    oriented-eqb oriented-eqb-sound
    (λ { (p , i) → choose (fst p) (Normal.component (fst p) i (Turns.hex-axis p i)) })
    (λ { (p , i) → fst p , not (snd p) }) refl (p , i)
