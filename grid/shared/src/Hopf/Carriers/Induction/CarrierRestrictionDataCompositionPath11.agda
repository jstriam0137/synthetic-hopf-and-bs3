{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath11 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData11 as PreviousPrograms
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities10 as LowerIdentities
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program11; TotalProgram11; programProp11; totalProp11; canonicalProgram11; canonicalTotal11; restrictProgram11; restrictTotal11; mapProgram11; mapTotal11; program11; lowerProgram11; cellProgram11; Program10; TotalProgram10; mapTotal10; restrictTotal10; canonicalTotal10)
  open P public

  module Low = LowerIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingComposition10; mappingRestriction10)

  module Composition {U : Region} {V W Z : Ambient}
    (k : Inc V W) (l : Inc W Z) (pair : TotalProgram11 U V) where

    fused : Inc V Z
    fused d v = l d (k d v)
    outputImage : Image U Z
    outputImage = composeImage {U = U} {V = V} {W = Z} fused (fst pair)
    lowerPair : TotalProgram10 U V
    lowerPair = fst pair , lowerProgram11 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) {R : Region} → TotalProgram10 R V → TotalProgram10 R Z
    action i {R = R} q = Right.rightPath
      {A = TotalProgram10 R Z}
      {x = mapTotal10 {U = R} {V = W} {W = Z} l
        (mapTotal10 {U = R} {V = V} {W = W} k q)}
      {y = mapTotal10 {U = R} {V = V} {W = Z} fused q}
      (Low.mappingComposition10 {U = R} {V = V} {W = W} {Z = Z} k l q) i

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram10 (Below p) Z}
        (action i {R = Below p}
          (restrictTotal10 {U = Below p} {V = U} {W = V}
            (includeFaces {U = U} {p = p} u) lowerPair))
        (restrictTotal10 {U = Below p} {V = U} {W = Z}
          (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
    sourceIdentity i p u = Low.mappingRestriction10
      {U = Below p} {V = U} {W = V} {Z = Z}
      (includeFaces {U = U} {p = p} u) fused lowerPair

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram10 (Below p) Z}
        (action i {R = Below p}
          (mapTotal10 {U = Below p} {V = T p} {W = V}
            (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
            (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p))))
        (mapTotal10 {U = Below p} {V = T p} {W = Z}
          (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
          (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p)))
    targetIdentity i p u = Low.mappingComposition10
      {U = Below p} {V = T p} {W = V} {Z = Z}
      (cellInclusion {U = U} {V = V} (fst pair) {p = p} u) fused
      (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = TotalProgram10 (Below p) V} {B = TotalProgram10 (Below p) Z}
      (action i {R = Below p})
      (restrictTotal10 {U = Below p} {V = U} {W = V}
        (includeFaces {U = U} {p = p} u) lowerPair)
      (mapTotal10 {U = Below p} {V = T p} {W = V}
        (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p)))
      (restrictTotal10 {U = Below p} {V = U} {W = Z}
        (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
      (mapTotal10 {U = Below p} {V = T p} {W = Z}
        (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
        (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p)))
      (sourceIdentity i p u) (targetIdentity i p u)

    comparison :
      mapTotal11 {U = U} {V = W} {W = Z} l
        (mapTotal11 {U = U} {V = V} {W = W} k pair)
      ≡ mapTotal11 {U = U} {V = V} {W = Z} fused pair
    comparison i = outputImage , program11 {U = U} {V = Z} {image = outputImage}
      (snd (action i {R = U} lowerPair))
      (λ p r u → Cell.mapPath i p u
        (cellProgram11 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

    lineIdentity : (i : I) → Id.Identity
      (comparison i) (mapTotal11 {U = U} {V = V} {W = Z} fused pair)
    lineIdentity i = Id.identity
      {A = TotalProgram11 U Z}
      {x = mapTotal11 {U = U} {V = V} {W = Z} fused pair}

    certificate : Id.Identity
      (mapTotal11 {U = U} {V = W} {W = Z} l
        (mapTotal11 {U = U} {V = V} {W = W} k pair))
      (mapTotal11 {U = U} {V = V} {W = Z} fused pair)
    certificate = lineIdentity i0

  open Composition public using ()
    renaming (comparison to mappingCompositionPath11; certificate to mappingComposition11)
