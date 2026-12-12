{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataCompositionPath10 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData10 as PreviousPrograms
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities9 as LowerIdentities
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program10; TotalProgram10; programProp10; totalProp10; canonicalProgram10; canonicalTotal10; restrictProgram10; restrictTotal10; mapProgram10; mapTotal10; program10; lowerProgram10; cellProgram10; Program9; TotalProgram9; mapTotal9; restrictTotal9; canonicalTotal9)
  open P public

  module Low = LowerIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingComposition9; mappingRestriction9)

  module Composition {U : Region} {V W Z : Ambient}
    (k : Inc V W) (l : Inc W Z) (pair : TotalProgram10 U V) where

    fused : Inc V Z
    fused d v = l d (k d v)
    outputImage : Image U Z
    outputImage = composeImage {U = U} {V = V} {W = Z} fused (fst pair)
    lowerPair : TotalProgram9 U V
    lowerPair = fst pair , lowerProgram10 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) {R : Region} → TotalProgram9 R V → TotalProgram9 R Z
    action i {R = R} q = Right.rightPath
      {A = TotalProgram9 R Z}
      {x = mapTotal9 {U = R} {V = W} {W = Z} l
        (mapTotal9 {U = R} {V = V} {W = W} k q)}
      {y = mapTotal9 {U = R} {V = V} {W = Z} fused q}
      (Low.mappingComposition9 {U = R} {V = V} {W = W} {Z = Z} k l q) i

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram9 (Below p) Z}
        (action i {R = Below p}
          (restrictTotal9 {U = Below p} {V = U} {W = V}
            (includeFaces {U = U} {p = p} u) lowerPair))
        (restrictTotal9 {U = Below p} {V = U} {W = Z}
          (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
    sourceIdentity i p u = Low.mappingRestriction9
      {U = Below p} {V = U} {W = V} {Z = Z}
      (includeFaces {U = U} {p = p} u) fused lowerPair

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity {A = TotalProgram9 (Below p) Z}
        (action i {R = Below p}
          (mapTotal9 {U = Below p} {V = T p} {W = V}
            (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
            (canonicalTotal9 (Below p) (T p) (propT p) (insideImage p))))
        (mapTotal9 {U = Below p} {V = T p} {W = Z}
          (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
          (canonicalTotal9 (Below p) (T p) (propT p) (insideImage p)))
    targetIdentity i p u = Low.mappingComposition9
      {U = Below p} {V = T p} {W = V} {Z = Z}
      (cellInclusion {U = U} {V = V} (fst pair) {p = p} u) fused
      (canonicalTotal9 (Below p) (T p) (propT p) (insideImage p))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = TotalProgram9 (Below p) V} {B = TotalProgram9 (Below p) Z}
      (action i {R = Below p})
      (restrictTotal9 {U = Below p} {V = U} {W = V}
        (includeFaces {U = U} {p = p} u) lowerPair)
      (mapTotal9 {U = Below p} {V = T p} {W = V}
        (cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (canonicalTotal9 (Below p) (T p) (propT p) (insideImage p)))
      (restrictTotal9 {U = Below p} {V = U} {W = Z}
        (includeFaces {U = U} {p = p} u) (action i {R = U} lowerPair))
      (mapTotal9 {U = Below p} {V = T p} {W = Z}
        (cellInclusion {U = U} {V = Z} outputImage {p = p} u)
        (canonicalTotal9 (Below p) (T p) (propT p) (insideImage p)))
      (sourceIdentity i p u) (targetIdentity i p u)

    comparison :
      mapTotal10 {U = U} {V = W} {W = Z} l
        (mapTotal10 {U = U} {V = V} {W = W} k pair)
      ≡ mapTotal10 {U = U} {V = V} {W = Z} fused pair
    comparison i = outputImage , program10 {U = U} {V = Z} {image = outputImage}
      (snd (action i {R = U} lowerPair))
      (λ p r u → Cell.mapPath i p u
        (cellProgram10 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

    lineIdentity : (i : I) → Id.Identity
      (comparison i) (mapTotal10 {U = U} {V = V} {W = Z} fused pair)
    lineIdentity i = Id.identity
      {A = TotalProgram10 U Z}
      {x = mapTotal10 {U = U} {V = V} {W = Z} fused pair}

    certificate : Id.Identity
      (mapTotal10 {U = U} {V = W} {W = Z} l
        (mapTotal10 {U = U} {V = V} {W = W} k pair))
      (mapTotal10 {U = U} {V = V} {W = Z} fused pair)
    certificate = lineIdentity i0

  open Composition public using ()
    renaming (comparison to mappingCompositionPath10; certificate to mappingComposition10)
