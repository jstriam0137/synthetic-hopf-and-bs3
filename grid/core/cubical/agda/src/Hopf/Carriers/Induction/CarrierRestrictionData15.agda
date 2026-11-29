{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionData15 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataInterface14 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program14; TotalProgram14; programProp14; totalProp14; canonicalProgram14; canonicalTotal14; restrictProgram14; restrictTotal14; mapProgram14; mapTotal14; mapCell14)
  open Previous public

  SourceProgram15 : (U : Region) (V : Ambient) (image : Image U V)
    (lower : Program14 U V image) (p : C) (u : Certificate U p) → TotalProgram14 (Below p) V
  SourceProgram15 U V image lower p u =
    directImage {U = U} {V = V} image {p = p} u ,
    restrictProgram14 {U = Below p} {V = U} {W = V}
      (includeFaces {U = U} {p = p} u) image lower

  TargetProgram15 : (U : Region) (V : Ambient) (image : Image U V)
    (p : C) (u : Certificate U p) → TotalProgram14 (Below p) V
  TargetProgram15 U V image p u =
    mapTotal14 {U = Below p} {V = T p} {W = V}
      (cellInclusion {U = U} {V = V} image {p = p} u)
      (canonicalTotal14 (Below p) (T p) (propT p) (insideImage p))

  Layer15 : (U : Region) (V : Ambient) (image : Image U V) → Program14 U V image → Type ℓ
  Layer15 U V image lower = (p : C) → rank p ≡ 14 → (u : Certificate U p) →
    SourceProgram15 U V image lower p u ≡ TargetProgram15 U V image p u

  Program15 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program15 U V image = Σ (Program14 U V image) (Layer15 U V image)

  program15 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program14 U V image) → Layer15 U V image lower → Program15 U V image
  program15 lower cells = lower , cells
  lowerProgram15 : {U : Region} {V : Ambient} {image : Image U V} →
    Program15 U V image → Program14 U V image
  lowerProgram15 = fst
  cellProgram15 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program15 U V image) →
    Layer15 U V image (lowerProgram15 {U = U} {V = V} {image = image} program)
  cellProgram15 = snd

  TotalProgram15 : Region → Ambient → Type ℓ
  TotalProgram15 U V = Σ (Image U V) (Program15 U V)

  abstract
    layerProp15 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program14 U V image) → isProp (Layer15 U V image lower)
    layerProp15 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp14 (Below p) V propV)
        (SourceProgram15 U V image lower p u) (TargetProgram15 U V image p u)

    programProp15 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program15 U V image)
    programProp15 U V propV image =
      isPropΣ {A = Program14 U V image} {B = Layer15 U V image}
        (programProp14 U V propV image) (layerProp15 U V propV image)

    totalProp15 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram15 U V)
    totalProp15 U V propV = isPropΣ {A = Image U V} {B = Program15 U V}
      (imageProp U V propV) (programProp15 U V propV)

  abstract
    canonicalProgram15 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program15 U V image
    canonicalProgram15 U V propV image = program15 {U = U} {V = V} {image = image}
      (canonicalProgram14 U V propV image)
      (λ p r u → totalProp14 (Below p) V propV
        (SourceProgram15 U V image (canonicalProgram14 U V propV image) p u)
        (TargetProgram15 U V image p u))
  canonicalTotal15 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram15 U V
  canonicalTotal15 U V propV image = image , canonicalProgram15 U V propV image

  restrictProgram15 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program15 V W image → Program15 U W (restrictImage {U = U} {V = V} {W = W} j image)
  restrictProgram15 {U = U} {V = V} {W = W} j image program =
    program15 {U = U} {V = W} {image = restrictImage {U = U} {V = V} {W = W} j image}
      (restrictProgram14 {U = U} {V = V} {W = W} j image
        (lowerProgram15 {U = V} {V = W} {image = image} program))
      (λ p r u → cellProgram15 {U = V} {V = W} {image = image} program p r
        (mapCertificate {U = U} {V = V} j {p = p} u))
  restrictTotal15 : {U V : Region} {W : Ambient} → Include U V → TotalProgram15 V W → TotalProgram15 U W
  restrictTotal15 {U = U} {V = V} {W = W} j pair =
    restrictImage {U = U} {V = V} {W = W} j (fst pair) ,
    restrictProgram15 {U = U} {V = V} {W = W} j (fst pair) (snd pair)

  mapProgram15 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program15 U V image → Program15 U W (composeImage {U = U} {V = V} {W = W} k image)
  mapProgram15 {U = U} {V = V} {W = W} k image program =
    program15 {U = U} {V = W} {image = composeImage {U = U} {V = V} {W = W} k image}
      (mapProgram14 {U = U} {V = V} {W = W} k image
        (lowerProgram15 {U = U} {V = V} {image = image} program))
      (λ p r u → Previous.mapCell14 U V W k
        (image , lowerProgram15 {U = U} {V = V} {image = image} program) p u
        (cellProgram15 {U = U} {V = V} {image = image} program p r u))
  mapTotal15 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram15 U V → TotalProgram15 U W
  mapTotal15 {U = U} {V = V} {W = W} k pair =
    composeImage {U = U} {V = V} {W = W} k (fst pair) ,
    mapProgram15 {U = U} {V = V} {W = W} k (fst pair) (snd pair)

  canonicalRestrict15 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal15 {U = U} {V = V} {W = W} j (canonicalTotal15 V W propW image) ≡
    canonicalTotal15 U W propW (restrictImage {U = U} {V = V} {W = W} j image)
  canonicalRestrict15 {U = U} j W propW image = totalProp15 U W propW _ _

  programContr15 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program15 U V image)
  programContr15 U V propV image = canonicalProgram15 U V propV image ,
    programProp15 U V propV image (canonicalProgram15 U V propV image)
