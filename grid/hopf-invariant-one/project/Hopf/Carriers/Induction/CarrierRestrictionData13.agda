{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionData13 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataInterface12 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program12; TotalProgram12; programProp12; totalProp12; canonicalProgram12; canonicalTotal12; restrictProgram12; restrictTotal12; mapProgram12; mapTotal12; mapCell12)
  open Previous public

  SourceProgram13 : (U : Region) (V : Ambient) (image : Image U V)
    (lower : Program12 U V image) (p : C) (u : Certificate U p) → TotalProgram12 (Below p) V
  SourceProgram13 U V image lower p u =
    directImage {U = U} {V = V} image {p = p} u ,
    restrictProgram12 {U = Below p} {V = U} {W = V}
      (includeFaces {U = U} {p = p} u) image lower

  TargetProgram13 : (U : Region) (V : Ambient) (image : Image U V)
    (p : C) (u : Certificate U p) → TotalProgram12 (Below p) V
  TargetProgram13 U V image p u =
    mapTotal12 {U = Below p} {V = T p} {W = V}
      (cellInclusion {U = U} {V = V} image {p = p} u)
      (canonicalTotal12 (Below p) (T p) (propT p) (insideImage p))

  Layer13 : (U : Region) (V : Ambient) (image : Image U V) → Program12 U V image → Type ℓ
  Layer13 U V image lower = (p : C) → rank p ≡ 12 → (u : Certificate U p) →
    SourceProgram13 U V image lower p u ≡ TargetProgram13 U V image p u

  Program13 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program13 U V image = Σ (Program12 U V image) (Layer13 U V image)

  program13 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program12 U V image) → Layer13 U V image lower → Program13 U V image
  program13 lower cells = lower , cells
  lowerProgram13 : {U : Region} {V : Ambient} {image : Image U V} →
    Program13 U V image → Program12 U V image
  lowerProgram13 = fst
  cellProgram13 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program13 U V image) →
    Layer13 U V image (lowerProgram13 {U = U} {V = V} {image = image} program)
  cellProgram13 = snd

  TotalProgram13 : Region → Ambient → Type ℓ
  TotalProgram13 U V = Σ (Image U V) (Program13 U V)

  abstract
    layerProp13 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program12 U V image) → isProp (Layer13 U V image lower)
    layerProp13 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp12 (Below p) V propV)
        (SourceProgram13 U V image lower p u) (TargetProgram13 U V image p u)

    programProp13 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program13 U V image)
    programProp13 U V propV image =
      isPropΣ {A = Program12 U V image} {B = Layer13 U V image}
        (programProp12 U V propV image) (layerProp13 U V propV image)

    totalProp13 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram13 U V)
    totalProp13 U V propV = isPropΣ {A = Image U V} {B = Program13 U V}
      (imageProp U V propV) (programProp13 U V propV)

  abstract
    canonicalProgram13 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program13 U V image
    canonicalProgram13 U V propV image = program13 {U = U} {V = V} {image = image}
      (canonicalProgram12 U V propV image)
      (λ p r u → totalProp12 (Below p) V propV
        (SourceProgram13 U V image (canonicalProgram12 U V propV image) p u)
        (TargetProgram13 U V image p u))
  canonicalTotal13 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram13 U V
  canonicalTotal13 U V propV image = image , canonicalProgram13 U V propV image

  restrictProgram13 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program13 V W image → Program13 U W (restrictImage {U = U} {V = V} {W = W} j image)
  restrictProgram13 {U = U} {V = V} {W = W} j image program =
    program13 {U = U} {V = W} {image = restrictImage {U = U} {V = V} {W = W} j image}
      (restrictProgram12 {U = U} {V = V} {W = W} j image
        (lowerProgram13 {U = V} {V = W} {image = image} program))
      (λ p r u → cellProgram13 {U = V} {V = W} {image = image} program p r
        (mapCertificate {U = U} {V = V} j {p = p} u))
  restrictTotal13 : {U V : Region} {W : Ambient} → Include U V → TotalProgram13 V W → TotalProgram13 U W
  restrictTotal13 {U = U} {V = V} {W = W} j pair =
    restrictImage {U = U} {V = V} {W = W} j (fst pair) ,
    restrictProgram13 {U = U} {V = V} {W = W} j (fst pair) (snd pair)

  mapProgram13 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program13 U V image → Program13 U W (composeImage {U = U} {V = V} {W = W} k image)
  mapProgram13 {U = U} {V = V} {W = W} k image program =
    program13 {U = U} {V = W} {image = composeImage {U = U} {V = V} {W = W} k image}
      (mapProgram12 {U = U} {V = V} {W = W} k image
        (lowerProgram13 {U = U} {V = V} {image = image} program))
      (λ p r u → Previous.mapCell12 U V W k
        (image , lowerProgram13 {U = U} {V = V} {image = image} program) p u
        (cellProgram13 {U = U} {V = V} {image = image} program p r u))
  mapTotal13 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram13 U V → TotalProgram13 U W
  mapTotal13 {U = U} {V = V} {W = W} k pair =
    composeImage {U = U} {V = V} {W = W} k (fst pair) ,
    mapProgram13 {U = U} {V = V} {W = W} k (fst pair) (snd pair)

  canonicalRestrict13 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal13 {U = U} {V = V} {W = W} j (canonicalTotal13 V W propW image) ≡
    canonicalTotal13 U W propW (restrictImage {U = U} {V = V} {W = W} j image)
  canonicalRestrict13 {U = U} j W propW image = totalProp13 U W propW _ _

  programContr13 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program13 U V image)
  programContr13 U V propV image = canonicalProgram13 U V propV image ,
    programProp13 U V propV image (canonicalProgram13 U V propV image)
