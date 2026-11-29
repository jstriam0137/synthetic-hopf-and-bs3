{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ExternalCore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.HITs.Sn.Base using (S₊)
import SyntheticGeometry.BS3.Closed as B
import SyntheticGeometry.Release035
import SyntheticGeometry.LibraryCore

sphere-loop-coordinate : (B.point ≡ B.point) ≃ S₊ 3
sphere-loop-coordinate = B.loops-sphere .fst

bundle-contraction = B.total-contractible
induced-product = B.multiply
induced-associator = B.associator
projective-limit = B.projective-limit
