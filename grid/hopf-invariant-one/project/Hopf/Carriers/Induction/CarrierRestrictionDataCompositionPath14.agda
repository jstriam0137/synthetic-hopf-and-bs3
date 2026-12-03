{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath14 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData14 as PreviousPrograms
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities13 as LowerIdentities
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program14; TotalProgram14; programProp14; totalProp14; canonicalProgram14; canonicalTotal14; restrictProgram14; restrictTotal14; mapProgram14; mapTotal14; program14; lowerProgram14; cellProgram14; Program13; TotalProgram13; mapTotal13; restrictTotal13; canonicalTotal13)
  open P public

  module Low = LowerIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingComposition13; mappingRestriction13)

  module Composition {U : Region} {V W Z : Ambient}
    (k : Inc V W) (l : Inc W Z) (pair : TotalProgram14 U V) where

    fused : Inc V Z
    fused d v = l d (k d v)
    outputImage : Image U Z
    outputImage = composeImage {U = U} {V = V} {W = Z} fused (fst pair)
    lowerPair : TotalProgram13 U V
    lowerPair = fst pair , lowerProgram14 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) {R : Region} → TotalProgram13 R V → TotalProgram13 R Z
    action i {R = R} q = Right.rightPath
      {A = TotalProgram13 R Z}
      {x = mapTotal13 {U = R} {V = W} {W = Z} l
        (mapTotal13 {U = R} {V = V} {W = W} k q)}
      {y = mapTotal13 {U = R} {V = V} {W = Z} fused q}
      (Low.mappingComposition13 {U = R} {V = V} {W = W} {Z = Z} k l q) i

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram13 (Below p) Z}
        (action i {R = Below p}
          (restrictTotal13 {U = Below p} {V = U} {W = V}
            (includeFaces {U = U} {p = p} u) lowerPair))
        (restrictTotal13 {U = Below p} {V = U} {W = Z}
          (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
    sourceIdentity i p u = Low.mappingRestriction13
      {U = Below p} {V = U} {W = V} {Z = Z}
      (includeFaces {U = U} {p = p} u) fused lowerPair

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram13 (Below p) Z}
        (action i {R = Below p}
          (mapTotal13 {U = Below p} {V = T p} {W = V}
            (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
            (canonicalTotal13 (Below p) (T p) (propT p) (insideImage p))))
        (mapTotal13 {U = Below p} {V = T p} {W = Z}
          (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
          (canonicalTotal13 (Below p) (T p) (propT p) (insideImage p)))
    targetIdentity i p u = Low.mappingComposition13
      {U = Below p} {V = T p} {W = V} {Z = Z}
      (cellInclusion {U = U} {V = V} (fst pair) {p = p} u) fused
      (canonicalTotal13 (Below p) (T p) (propT p) (insideImage p))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = TotalProgram13 (Below p) V} {B = TotalProgram13 (Below p) Z}
      (action i {R = Below p})
      (restrictTotal13 {U = Below p} {V = U} {W = V}
        (includeFaces {U = U} {p = p} u) lowerPair)
      (mapTotal13 {U = Below p} {V = T p} {W = V}
        (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (canonicalTotal13 (Below p) (T p) (propT p) (insideImage p)))
      (restrictTotal13 {U = Below p} {V = U} {W = Z}
        (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
      (mapTotal13 {U = Below p} {V = T p} {W = Z}
        (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
        (canonicalTotal13 (Below p) (T p) (propT p) (insideImage p)))
      (sourceIdentity i p u) (targetIdentity i p u)

    comparison :
      mapTotal14 {U = U} {V = W} {W = Z} l
        (mapTotal14 {U = U} {V = V} {W = W} k pair)
      ≡ mapTotal14 {U = U} {V = V} {W = Z} fused pair
    comparison i = outputImage , program14 {U = U} {V = Z} {image = outputImage}
      (snd (action i {R = U} lowerPair))
      (λ p r u → Cell.mapPath i p u
        (cellProgram14 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

    lineIdentity : (i : I) → Id.Identity
      (comparison i) (mapTotal14 {U = U} {V = V} {W = Z} fused pair)
    lineIdentity i = Id.identity
      {A = TotalProgram14 U Z}
      {x = mapTotal14 {U = U} {V = V} {W = Z} fused pair}

    certificate : Id.Identity
      (mapTotal14 {U = U} {V = W} {W = Z} l
        (mapTotal14 {U = U} {V = V} {W = W} k pair))
      (mapTotal14 {U = U} {V = V} {W = Z} fused pair)
    certificate = lineIdentity i0

  open Composition public using ()
    renaming (comparison to mappingCompositionPath14; certificate to mappingComposition14)
