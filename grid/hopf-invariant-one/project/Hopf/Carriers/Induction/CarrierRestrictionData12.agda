{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionData12 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataInterface11 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program11; TotalProgram11; programProp11; totalProp11; canonicalProgram11; canonicalTotal11; restrictProgram11; restrictTotal11; mapProgram11; mapTotal11; mapCell11)
  open Previous public

  SourceProgram12 : (U : Region) (V : Ambient) (image : Image U V)
    (lower : Program11 U V image) (p : C) (u : Certificate U p) → TotalProgram11 (Below p) V
  SourceProgram12 U V image lower p u =
    directImage {U = U} {V = V} image {p = p} u ,
    restrictProgram11 {U = Below p} {V = U} {W = V}
      (includeFaces {U = U} {p = p} u) image lower

  TargetProgram12 : (U : Region) (V : Ambient) (image : Image U V)
    (p : C) (u : Certificate U p) → TotalProgram11 (Below p) V
  TargetProgram12 U V image p u =
    mapTotal11 {U = Below p} {V = T p} {W = V}
      (cellInclusion {U = U} {V = V} image {p = p} u)
      (canonicalTotal11 (Below p) (T p) (propT p) (insideImage p))

  Layer12 : (U : Region) (V : Ambient) (image : Image U V) → Program11 U V image → Type ℓ
  Layer12 U V image lower = (p : C) → rank p ≡ 11 → (u : Certificate U p) →
    SourceProgram12 U V image lower p u ≡ TargetProgram12 U V image p u

  Program12 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program12 U V image = Σ (Program11 U V image) (Layer12 U V image)

  program12 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program11 U V image) → Layer12 U V image lower → Program12 U V image
  program12 lower cells = lower , cells
  lowerProgram12 : {U : Region} {V : Ambient} {image : Image U V} →
    Program12 U V image → Program11 U V image
  lowerProgram12 = fst
  cellProgram12 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program12 U V image) →
    Layer12 U V image (lowerProgram12 {U = U} {V = V} {image = image} program)
  cellProgram12 = snd

  TotalProgram12 : Region → Ambient → Type ℓ
  TotalProgram12 U V = Σ (Image U V) (Program12 U V)

  abstract
    layerProp12 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program11 U V image) → isProp (Layer12 U V image lower)
    layerProp12 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp11 (Below p) V propV)
        (SourceProgram12 U V image lower p u) (TargetProgram12 U V image p u)

    programProp12 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program12 U V image)
    programProp12 U V propV image =
      isPropΣ {A = Program11 U V image} {B = Layer12 U V image}
        (programProp11 U V propV image) (layerProp12 U V propV image)

    totalProp12 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram12 U V)
    totalProp12 U V propV = isPropΣ {A = Image U V} {B = Program12 U V}
      (imageProp U V propV) (programProp12 U V propV)

  abstract
    canonicalProgram12 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program12 U V image
    canonicalProgram12 U V propV image = program12 {U = U} {V = V} {image = image}
      (canonicalProgram11 U V propV image)
      (λ p r u → totalProp11 (Below p) V propV
        (SourceProgram12 U V image (canonicalProgram11 U V propV image) p u)
        (TargetProgram12 U V image p u))
  canonicalTotal12 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram12 U V
  canonicalTotal12 U V propV image = image , canonicalProgram12 U V propV image

  restrictProgram12 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program12 V W image → Program12 U W (restrictImage {U = U} {V = V} {W = W} j image)
  restrictProgram12 {U = U} {V = V} {W = W} j image program =
    program12 {U = U} {V = W} {image = restrictImage {U = U} {V = V} {W = W} j image}
      (restrictProgram11 {U = U} {V = V} {W = W} j image
        (lowerProgram12 {U = V} {V = W} {image = image} program))
      (λ p r u → cellProgram12 {U = V} {V = W} {image = image} program p r
        (mapCertificate {U = U} {V = V} j {p = p} u))
  restrictTotal12 : {U V : Region} {W : Ambient} → Include U V → TotalProgram12 V W → TotalProgram12 U W
  restrictTotal12 {U = U} {V = V} {W = W} j pair =
    restrictImage {U = U} {V = V} {W = W} j (fst pair) ,
    restrictProgram12 {U = U} {V = V} {W = W} j (fst pair) (snd pair)

  mapProgram12 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program12 U V image → Program12 U W (composeImage {U = U} {V = V} {W = W} k image)
  mapProgram12 {U = U} {V = V} {W = W} k image program =
    program12 {U = U} {V = W} {image = composeImage {U = U} {V = V} {W = W} k image}
      (mapProgram11 {U = U} {V = V} {W = W} k image
        (lowerProgram12 {U = U} {V = V} {image = image} program))
      (λ p r u → Previous.mapCell11 U V W k
        (image , lowerProgram12 {U = U} {V = V} {image = image} program) p u
        (cellProgram12 {U = U} {V = V} {image = image} program p r u))
  mapTotal12 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram12 U V → TotalProgram12 U W
  mapTotal12 {U = U} {V = V} {W = W} k pair =
    composeImage {U = U} {V = V} {W = W} k (fst pair) ,
    mapProgram12 {U = U} {V = V} {W = W} k (fst pair) (snd pair)

  canonicalRestrict12 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal12 {U = U} {V = V} {W = W} j (canonicalTotal12 V W propW image) ≡
    canonicalTotal12 U W propW (restrictImage {U = U} {V = V} {W = W} j image)
  canonicalRestrict12 {U = U} j W propW image = totalProp12 U W propW _ _

  programContr12 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program12 U V image)
  programContr12 U V propV image = canonicalProgram12 U V propV image ,
    programProp12 U V propV image (canonicalProgram12 U V propV image)
