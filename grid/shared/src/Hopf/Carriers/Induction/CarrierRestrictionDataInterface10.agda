{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataInterface10 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities10 as Certificates
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityPathMap as Operations

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Certified = Certificates.Construction C D pr le weak rank ident T propT inside
    using (module P; restrictionComposition10; mappingComposition10; mappingRestriction10)
  open Certified public
  open P public

  restrictCell10 : (U V : Region) (W : Ambient) (j : Include U V)
    (pair : TotalProgram10 V W) (p : C) (u : Certificate U p) →
    Path (TotalProgram10 (Below p) W)
      (restrictTotal10 {U = Below p} {V = V} {W = W}
        (includeFaces {U = V} {p = p} (mapCertificate {U = U} {V = V} j {p = p} u)) pair)
      (mapTotal10 {U = Below p} {V = T p} {W = W}
        (cellInclusion {U = V} {V = W} (fst pair) {p = p} (mapCertificate {U = U} {V = V} j {p = p} u))
        (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p))) →
    Path (TotalProgram10 (Below p) W)
      (restrictTotal10 {U = Below p} {V = U} {W = W}
        (includeFaces {U = U} {p = p} u) (restrictTotal10 {U = U} {V = V} {W = W} j pair))
      (mapTotal10 {U = Below p} {V = T p} {W = W}
        (cellInclusion {U = V} {V = W} (fst pair) {p = p} (mapCertificate {U = U} {V = V} j {p = p} u))
        (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p)))
  restrictCell10 U V W j pair p u path = Id.castPath
    {A = TotalProgram10 (Below p) W}
    (Id.reverse (restrictionComposition10 {U = Below p} {V = U} {W = V} {Z = W}
      (includeFaces {U = U} {p = p} u) j pair))
    Id.identity path

  module MapCell10 (U : Region) (V W : Ambient) (k : Inc V W)
    (pair : TotalProgram10 U V) (p : C) (u : Certificate U p) =
    Operations.PathMap
      {A = TotalProgram10 (Below p) V} {B = TotalProgram10 (Below p) W}
      (mapTotal10 {U = Below p} {V = V} {W = W} k)
      (restrictTotal10 {U = Below p} {V = U} {W = V}
        (includeFaces {U = U} {p = p} u) pair)
      (mapTotal10 {U = Below p} {V = T p} {W = V}
        (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p)))
      (restrictTotal10 {U = Below p} {V = U} {W = W}
        (includeFaces {U = U} {p = p} u)
        (mapTotal10 {U = U} {V = V} {W = W} k pair))
      (mapTotal10 {U = Below p} {V = T p} {W = W}
        (λ d t → k d (cellInclusion {U = U} {V = V} (fst pair) {p = p} u d t))
        (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p)))
      (mappingRestriction10 {U = Below p} {V = U} {W = V} {Z = W}
        (includeFaces {U = U} {p = p} u) k pair)
      (mappingComposition10 {U = Below p} {V = T p} {W = V} {Z = W}
        (cellInclusion {U = U} {V = V} (fst pair) {p = p} u) k
        (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p)))
  open MapCell10 public using () renaming (mapPath to mapCell10)
