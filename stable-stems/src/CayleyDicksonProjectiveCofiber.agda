{-# OPTIONS --safe --cubical --guardedness #-}
module CayleyDicksonProjectiveCofiber where

import SyntheticGeometry.BS3.Selected.Closed as Selected
import SyntheticGeometry.BS3.SyntheticS3Delooping as D
import RightHopfProjectiveCofiber as Cofiber
import CayleyDicksonPointedProjection as Hopf
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
import Cubical.HITs.Pushout as P

open Cofiber.WithCoordinate D.BS3∙ D.sphere-to-loops Selected.product public

pointed-projection-cofiber : P.cofib (Hopf.projection-pointed .fst) ≃ Q.HP 2
pointed-projection-cofiber = cofiber-to-plane
