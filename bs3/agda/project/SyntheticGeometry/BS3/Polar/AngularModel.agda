{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.AngularModel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.HITs.Susp
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base

module Construction (T : TwoPointSets) (perm : T .fst ≃ T .fst) where
  suspend-perm : Susp (T .fst) ≃ Susp (T .fst)
  suspend-perm = isoToEquiv (IsoType→IsoSusp (equivToIso perm))
  suspension-join : Susp (T .fst) ≃ J.join Bool (T .fst)
  suspension-join = compEquiv Susp≃joinBool (isoToEquiv J.join-comm)
  model : Susp (T .fst) ≃ J.join Bool (T .fst)
  model = compEquiv suspend-perm suspension-join
  origin : polar-base
  origin = T , polar-point T
  angle : J.join Bool (T .fst) ≃ polar-circle origin
  angle = compEquiv (invEquiv model) (polar-radius T .fst)
  pole : Bool → Susp (T .fst)
  pole true = north
  pole false = south
  endpoint : (b : Bool) → angle .fst (J.inl b) ≡ polar-radius T .fst .fst (pole b)
  endpoint true = cong (polar-radius T .fst .fst) (retEq model north)
  endpoint false = cong (polar-radius T .fst .fst) (retEq model south)

module Canonical (T : TwoPointSets) = Construction T (polar-swap T)
