{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionData14 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataInterface13 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program13; TotalProgram13; programProp13; totalProp13; canonicalProgram13; canonicalTotal13; restrictProgram13; restrictTotal13; mapProgram13; mapTotal13; mapCell13)
  open Previous public

  SourceProgram14 : (U : Region) (V : Ambient) (image : Image U V)
    (lower : Program13 U V image) (p : C) (u : Certificate U p) → TotalProgram13 (Below p) V
  SourceProgram14 U V image lower p u =
    directImage {U = U} {V = V} image {p = p} u ,
    restrictProgram13 {U = Below p} {V = U} {W = V}
      (includeFaces {U = U} {p = p} u) image lower

  TargetProgram14 : (U : Region) (V : Ambient) (image : Image U V)
    (p : C) (u : Certificate U p) → TotalProgram13 (Below p) V
  TargetProgram14 U V image p u =
    mapTotal13 {U = Below p} {V = T p} {W = V}
      (cellInclusion {U = U} {V = V} image {p = p} u)
      (canonicalTotal13 (Below p) (T p) (propT p) (insideImage p))

  Layer14 : (U : Region) (V : Ambient) (image : Image U V) → Program13 U V image → Type ℓ
  Layer14 U V image lower = (p : C) → rank p ≡ 13 → (u : Certificate U p) →
    SourceProgram14 U V image lower p u ≡ TargetProgram14 U V image p u

  Program14 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program14 U V image = Σ (Program13 U V image) (Layer14 U V image)

  program14 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program13 U V image) → Layer14 U V image lower → Program14 U V image
  program14 lower cells = lower , cells
  lowerProgram14 : {U : Region} {V : Ambient} {image : Image U V} →
    Program14 U V image → Program13 U V image
  lowerProgram14 = fst
  cellProgram14 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program14 U V image) →
    Layer14 U V image (lowerProgram14 {U = U} {V = V} {image = image} program)
  cellProgram14 = snd

  TotalProgram14 : Region → Ambient → Type ℓ
  TotalProgram14 U V = Σ (Image U V) (Program14 U V)

  abstract
    layerProp14 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program13 U V image) → isProp (Layer14 U V image lower)
    layerProp14 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp13 (Below p) V propV)
        (SourceProgram14 U V image lower p u) (TargetProgram14 U V image p u)

    programProp14 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program14 U V image)
    programProp14 U V propV image =
      isPropΣ {A = Program13 U V image} {B = Layer14 U V image}
        (programProp13 U V propV image) (layerProp14 U V propV image)

    totalProp14 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram14 U V)
    totalProp14 U V propV = isPropΣ {A = Image U V} {B = Program14 U V}
      (imageProp U V propV) (programProp14 U V propV)

  abstract
    canonicalProgram14 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program14 U V image
    canonicalProgram14 U V propV image = program14 {U = U} {V = V} {image = image}
      (canonicalProgram13 U V propV image)
      (λ p r u → totalProp13 (Below p) V propV
        (SourceProgram14 U V image (canonicalProgram13 U V propV image) p u)
        (TargetProgram14 U V image p u))
  canonicalTotal14 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram14 U V
  canonicalTotal14 U V propV image = image , canonicalProgram14 U V propV image

  restrictProgram14 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program14 V W image → Program14 U W (restrictImage {U = U} {V = V} {W = W} j image)
  restrictProgram14 {U = U} {V = V} {W = W} j image program =
    program14 {U = U} {V = W} {image = restrictImage {U = U} {V = V} {W = W} j image}
      (restrictProgram13 {U = U} {V = V} {W = W} j image
        (lowerProgram14 {U = V} {V = W} {image = image} program))
      (λ p r u → cellProgram14 {U = V} {V = W} {image = image} program p r
        (mapCertificate {U = U} {V = V} j {p = p} u))
  restrictTotal14 : {U V : Region} {W : Ambient} → Include U V → TotalProgram14 V W → TotalProgram14 U W
  restrictTotal14 {U = U} {V = V} {W = W} j pair =
    restrictImage {U = U} {V = V} {W = W} j (fst pair) ,
    restrictProgram14 {U = U} {V = V} {W = W} j (fst pair) (snd pair)

  mapProgram14 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program14 U V image → Program14 U W (composeImage {U = U} {V = V} {W = W} k image)
  mapProgram14 {U = U} {V = V} {W = W} k image program =
    program14 {U = U} {V = W} {image = composeImage {U = U} {V = V} {W = W} k image}
      (mapProgram13 {U = U} {V = V} {W = W} k image
        (lowerProgram14 {U = U} {V = V} {image = image} program))
      (λ p r u → Previous.mapCell13 U V W k
        (image , lowerProgram14 {U = U} {V = V} {image = image} program) p u
        (cellProgram14 {U = U} {V = V} {image = image} program p r u))
  mapTotal14 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram14 U V → TotalProgram14 U W
  mapTotal14 {U = U} {V = V} {W = W} k pair =
    composeImage {U = U} {V = V} {W = W} k (fst pair) ,
    mapProgram14 {U = U} {V = V} {W = W} k (fst pair) (snd pair)

  canonicalRestrict14 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal14 {U = U} {V = V} {W = W} j (canonicalTotal14 V W propW image) ≡
    canonicalTotal14 U W propW (restrictImage {U = U} {V = V} {W = W} j image)
  canonicalRestrict14 {U = U} j W propW image = totalProp14 U W propW _ _

  programContr14 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program14 U V image)
  programContr14 U V propV image = canonicalProgram14 U V propV image ,
    programProp14 U V propV image (canonicalProgram14 U V propV image)
