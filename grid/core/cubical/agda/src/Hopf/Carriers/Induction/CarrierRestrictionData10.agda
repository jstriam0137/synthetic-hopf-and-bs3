{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionData10 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataInterface9 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program9; TotalProgram9; programProp9; totalProp9; canonicalProgram9; canonicalTotal9; restrictProgram9; restrictTotal9; mapProgram9; mapTotal9; mapCell9)
  open Previous public

  SourceProgram10 : (U : Region) (V : Ambient) (image : Image U V)
    (lower : Program9 U V image) (p : C) (u : Certificate U p) → TotalProgram9 (Below p) V
  SourceProgram10 U V image lower p u =
    directImage {U = U} {V = V} image {p = p} u ,
    restrictProgram9 {U = Below p} {V = U} {W = V}
      (includeFaces {U = U} {p = p} u) image lower

  TargetProgram10 : (U : Region) (V : Ambient) (image : Image U V)
    (p : C) (u : Certificate U p) → TotalProgram9 (Below p) V
  TargetProgram10 U V image p u =
    mapTotal9 {U = Below p} {V = T p} {W = V}
      (cellInclusion {U = U} {V = V} image {p = p} u)
      (canonicalTotal9 (Below p) (T p) (propT p) (insideImage p))

  Layer10 : (U : Region) (V : Ambient) (image : Image U V) → Program9 U V image → Type ℓ
  Layer10 U V image lower = (p : C) → rank p ≡ 9 → (u : Certificate U p) →
    SourceProgram10 U V image lower p u ≡ TargetProgram10 U V image p u

  Program10 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program10 U V image = Σ (Program9 U V image) (Layer10 U V image)

  program10 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program9 U V image) → Layer10 U V image lower → Program10 U V image
  program10 lower cells = lower , cells
  lowerProgram10 : {U : Region} {V : Ambient} {image : Image U V} →
    Program10 U V image → Program9 U V image
  lowerProgram10 = fst
  cellProgram10 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program10 U V image) →
    Layer10 U V image (lowerProgram10 {U = U} {V = V} {image = image} program)
  cellProgram10 = snd

  TotalProgram10 : Region → Ambient → Type ℓ
  TotalProgram10 U V = Σ (Image U V) (Program10 U V)

  abstract
    layerProp10 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program9 U V image) → isProp (Layer10 U V image lower)
    layerProp10 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp9 (Below p) V propV)
        (SourceProgram10 U V image lower p u) (TargetProgram10 U V image p u)

    programProp10 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program10 U V image)
    programProp10 U V propV image =
      isPropΣ {A = Program9 U V image} {B = Layer10 U V image}
        (programProp9 U V propV image) (layerProp10 U V propV image)

    totalProp10 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram10 U V)
    totalProp10 U V propV = isPropΣ {A = Image U V} {B = Program10 U V}
      (imageProp U V propV) (programProp10 U V propV)

  abstract
    canonicalProgram10 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program10 U V image
    canonicalProgram10 U V propV image = program10 {U = U} {V = V} {image = image}
      (canonicalProgram9 U V propV image)
      (λ p r u → totalProp9 (Below p) V propV
        (SourceProgram10 U V image (canonicalProgram9 U V propV image) p u)
        (TargetProgram10 U V image p u))
  canonicalTotal10 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram10 U V
  canonicalTotal10 U V propV image = image , canonicalProgram10 U V propV image

  restrictProgram10 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program10 V W image → Program10 U W (restrictImage {U = U} {V = V} {W = W} j image)
  restrictProgram10 {U = U} {V = V} {W = W} j image program =
    program10 {U = U} {V = W} {image = restrictImage {U = U} {V = V} {W = W} j image}
      (restrictProgram9 {U = U} {V = V} {W = W} j image
        (lowerProgram10 {U = V} {V = W} {image = image} program))
      (λ p r u → cellProgram10 {U = V} {V = W} {image = image} program p r
        (mapCertificate {U = U} {V = V} j {p = p} u))
  restrictTotal10 : {U V : Region} {W : Ambient} → Include U V → TotalProgram10 V W → TotalProgram10 U W
  restrictTotal10 {U = U} {V = V} {W = W} j pair =
    restrictImage {U = U} {V = V} {W = W} j (fst pair) ,
    restrictProgram10 {U = U} {V = V} {W = W} j (fst pair) (snd pair)

  mapProgram10 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program10 U V image → Program10 U W (composeImage {U = U} {V = V} {W = W} k image)
  mapProgram10 {U = U} {V = V} {W = W} k image program =
    program10 {U = U} {V = W} {image = composeImage {U = U} {V = V} {W = W} k image}
      (mapProgram9 {U = U} {V = V} {W = W} k image
        (lowerProgram10 {U = U} {V = V} {image = image} program))
      (λ p r u → Previous.mapCell9 U V W k
        (image , lowerProgram10 {U = U} {V = V} {image = image} program) p u
        (cellProgram10 {U = U} {V = V} {image = image} program p r u))
  mapTotal10 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram10 U V → TotalProgram10 U W
  mapTotal10 {U = U} {V = V} {W = W} k pair =
    composeImage {U = U} {V = V} {W = W} k (fst pair) ,
    mapProgram10 {U = U} {V = V} {W = W} k (fst pair) (snd pair)

  canonicalRestrict10 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal10 {U = U} {V = V} {W = W} j (canonicalTotal10 V W propW image) ≡
    canonicalTotal10 U W propW (restrictImage {U = U} {V = V} {W = W} j image)
  canonicalRestrict10 {U = U} j W propW image = totalProp10 U W propW _ _

  programContr10 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program10 U V image)
  programContr10 U V propV image = canonicalProgram10 U V propV image ,
    programProp10 U V propV image (canonicalProgram10 U V propV image)
