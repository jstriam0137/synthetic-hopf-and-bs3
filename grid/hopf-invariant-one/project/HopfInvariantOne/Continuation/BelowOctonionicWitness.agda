{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.BelowOctonionicWitness where

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Hopf.Spheres.Octonionic as Octonions
open import HopfInvariantOne.Geometry.SevenSphereHSpaceBasepoint using (at-standard-point)

octonionic-hspace : HSpace (S₊∙ 7)
octonionic-hspace = at-standard-point Octonions.T.e Octonions.hspace
