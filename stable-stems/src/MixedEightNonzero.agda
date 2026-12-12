{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MixedEightNonzero where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
import CayleyDicksonPlaneExtension as Plane
import MixedProjectiveMap as Map
import MixedCharacteristicPlane as Eight
import MixedSlantPlane as Mix
import MixedSlantObstruction as Obstruction

private
  module From (r : Plane.Extension) (k : Map.PlaneLift) where
    module M = Mix.On r k

    -- The restriction of the extension has degree eight. Pulling the
    -- square back along the tensor product doubles its mixed coefficient.
    contradiction : ⊥
    contradiction = Obstruction.Variation.impossible M.F
      (M.degree-sixteen (Eight.extension-multiple r))

-- Both choices are merely inhabited. They are eliminated into the
-- contradiction, keeping the classifying homotopy of the plane lift.
abstract
  eight-nonzero : Plane.Test.Null 8 → ⊥
  eight-nonzero z = PT.rec2 isProp⊥ From.contradiction
    (Plane.eight-zero→plane-extension z) Map.plane-lift
