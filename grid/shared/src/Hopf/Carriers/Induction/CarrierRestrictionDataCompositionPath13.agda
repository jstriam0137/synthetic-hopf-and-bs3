{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath13 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData13 as PreviousPrograms
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities12 as LowerIdentities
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program13; TotalProgram13; programProp13; totalProp13; canonicalProgram13; canonicalTotal13; restrictProgram13; restrictTotal13; mapProgram13; mapTotal13; program13; lowerProgram13; cellProgram13; Program12; TotalProgram12; mapTotal12; restrictTotal12; canonicalTotal12)
  open P public

  module Low = LowerIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingComposition12; mappingRestriction12)

  module Composition {U : Region} {V W Z : Ambient}
    (k : Inc V W) (l : Inc W Z) (pair : TotalProgram13 U V) where

    fused : Inc V Z
    fused d v = l d (k d v)
    outputImage : Image U Z
    outputImage = composeImage {U = U} {V = V} {W = Z} fused (fst pair)
    lowerPair : TotalProgram12 U V
    lowerPair = fst pair , lowerProgram13 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) {R : Region} → TotalProgram12 R V → TotalProgram12 R Z
    action i {R = R} q = Right.rightPath
      {A = TotalProgram12 R Z}
      {x = mapTotal12 {U = R} {V = W} {W = Z} l
        (mapTotal12 {U = R} {V = V} {W = W} k q)}
      {y = mapTotal12 {U = R} {V = V} {W = Z} fused q}
      (Low.mappingComposition12 {U = R} {V = V} {W = W} {Z = Z} k l q) i

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram12 (Below p) Z}
        (action i {R = Below p}
          (restrictTotal12 {U = Below p} {V = U} {W = V}
            (includeFaces {U = U} {p = p} u) lowerPair))
        (restrictTotal12 {U = Below p} {V = U} {W = Z}
          (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
    sourceIdentity i p u = Low.mappingRestriction12
      {U = Below p} {V = U} {W = V} {Z = Z}
      (includeFaces {U = U} {p = p} u) fused lowerPair

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram12 (Below p) Z}
        (action i {R = Below p}
          (mapTotal12 {U = Below p} {V = T p} {W = V}
            (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
            (canonicalTotal12 (Below p) (T p) (propT p) (insideImage p))))
        (mapTotal12 {U = Below p} {V = T p} {W = Z}
          (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
          (canonicalTotal12 (Below p) (T p) (propT p) (insideImage p)))
    targetIdentity i p u = Low.mappingComposition12
      {U = Below p} {V = T p} {W = V} {Z = Z}
      (cellInclusion {U = U} {V = V} (fst pair) {p = p} u) fused
      (canonicalTotal12 (Below p) (T p) (propT p) (insideImage p))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = TotalProgram12 (Below p) V} {B = TotalProgram12 (Below p) Z}
      (action i {R = Below p})
      (restrictTotal12 {U = Below p} {V = U} {W = V}
        (includeFaces {U = U} {p = p} u) lowerPair)
      (mapTotal12 {U = Below p} {V = T p} {W = V}
        (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (canonicalTotal12 (Below p) (T p) (propT p) (insideImage p)))
      (restrictTotal12 {U = Below p} {V = U} {W = Z}
        (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
      (mapTotal12 {U = Below p} {V = T p} {W = Z}
        (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
        (canonicalTotal12 (Below p) (T p) (propT p) (insideImage p)))
      (sourceIdentity i p u) (targetIdentity i p u)

    comparison :
      mapTotal13 {U = U} {V = W} {W = Z} l
        (mapTotal13 {U = U} {V = V} {W = W} k pair)
      ≡ mapTotal13 {U = U} {V = V} {W = Z} fused pair
    comparison i = outputImage , program13 {U = U} {V = Z} {image = outputImage}
      (snd (action i {R = U} lowerPair))
      (λ p r u → Cell.mapPath i p u
        (cellProgram13 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

    lineIdentity : (i : I) → Id.Identity
      (comparison i) (mapTotal13 {U = U} {V = V} {W = Z} fused pair)
    lineIdentity i = Id.identity
      {A = TotalProgram13 U Z}
      {x = mapTotal13 {U = U} {V = V} {W = Z} fused pair}

    certificate : Id.Identity
      (mapTotal13 {U = U} {V = W} {W = Z} l
        (mapTotal13 {U = U} {V = V} {W = W} k pair))
      (mapTotal13 {U = U} {V = V} {W = Z} fused pair)
    certificate = lineIdentity i0

  open Composition public using ()
    renaming (comparison to mappingCompositionPath13; certificate to mappingComposition13)
