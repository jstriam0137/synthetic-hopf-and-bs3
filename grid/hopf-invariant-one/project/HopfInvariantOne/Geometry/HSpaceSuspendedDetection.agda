{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.HSpaceSuspendedDetection where

-- For every actual positive sphere H-space, the top square on its
-- Hopf attachment remains nonzero as the same operation on every
-- iterated suspension of that specific map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat hiding (iter)
open import Cubical.Data.Nat.Order
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import HopfInvariantOne.Geometry.SphereHSpaceMod2 as Hopf
import HopfInvariantOne.Geometry.IteratedTopSquare as Iterated
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)

module FromSphere (n : ℕ) (H : HSpace (S₊∙ (suc n))) where
  module F = Hopf.FromHSpace n H
  d = 2 + n
  original : Witness (cofib∙ F.sphere-map) d d ≤-refl
  original = Iterated.unreduced (cofib∙ F.sphere-map) (suc n) d ≤-refl F.lower (F.top-square-nonzero ≤-refl)
  module S = Iterated.SphereMap (2 + 2 · n) (suc n) F.sphere-map
  module Stable = S.Square d d ≤-refl original
  nonzero-square : (r : ℕ) → Witness (cofib∙ (S.iter r)) (r + d) d (Stable.bound r)
  nonzero-square = Stable.persists
