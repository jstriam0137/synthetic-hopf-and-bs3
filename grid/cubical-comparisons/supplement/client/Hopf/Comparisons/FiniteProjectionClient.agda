{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Comparisons.FiniteProjectionClient where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Exact using (IsExact)
open import Cubical.Algebra.Group.Morphisms
import Hopf.Spheres.Complex as C
import Hopf.Spheres.Quaternionic as H
import Hopf.Spheres.Octonionic as O
import Hopf.Comparisons.FiniteTupleExports as E

complexMap : fst E.Complex.projection ≡ C.complexHopf
complexMap = refl

quaternionicMap : fst E.Quaternions.projection ≡ H.quaternionicHopf
quaternionicMap = refl

octonionicMap : fst E.Octonions.projection ≡ O.octonionicHopf
octonionicMap = refl

complexNumber : E.Complex.number ≡ 2
complexNumber = E.Complex.numberIsTwo

quaternionicExact : IsExact E.Quaternions.first E.Quaternions.boundary
quaternionicExact = E.Quaternions.exact
