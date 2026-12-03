{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionData9 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData8 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program8; TotalProgram8; programProp8; totalProp8; canonicalProgram8; canonicalTotal8; restrictProgram8; restrictTotal8; mapProgram8; mapTotal8)
  open Previous public

  SourceProgram9 : (U : Region) (V : Ambient) (image : Image U V)
    (lower : Program8 U V image) (p : C) (u : Certificate U p) → TotalProgram8 (Below p) V
  SourceProgram9 U V image lower p u =
    directImage {U = U} {V = V} image {p = p} u ,
    restrictProgram8 {U = Below p} {V = U} {W = V}
      (includeFaces {U = U} {p = p} u) image lower

  TargetProgram9 : (U : Region) (V : Ambient) (image : Image U V)
    (p : C) (u : Certificate U p) → TotalProgram8 (Below p) V
  TargetProgram9 U V image p u =
    mapTotal8 {U = Below p} {V = T p} {W = V}
      (cellInclusion {U = U} {V = V} image {p = p} u)
      (canonicalTotal8 (Below p) (T p) (propT p) (insideImage p))

  Layer9 : (U : Region) (V : Ambient) (image : Image U V) → Program8 U V image → Type ℓ
  Layer9 U V image lower = (p : C) → rank p ≡ 8 → (u : Certificate U p) →
    SourceProgram9 U V image lower p u ≡ TargetProgram9 U V image p u

  Program9 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program9 U V image = Σ (Program8 U V image) (Layer9 U V image)

  program9 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program8 U V image) → Layer9 U V image lower → Program9 U V image
  program9 lower cells = lower , cells
  lowerProgram9 : {U : Region} {V : Ambient} {image : Image U V} →
    Program9 U V image → Program8 U V image
  lowerProgram9 = fst
  cellProgram9 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program9 U V image) →
    Layer9 U V image (lowerProgram9 {U = U} {V = V} {image = image} program)
  cellProgram9 = snd

  TotalProgram9 : Region → Ambient → Type ℓ
  TotalProgram9 U V = Σ (Image U V) (Program9 U V)

  abstract
    layerProp9 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program8 U V image) → isProp (Layer9 U V image lower)
    layerProp9 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp8 (Below p) V propV)
        (SourceProgram9 U V image lower p u) (TargetProgram9 U V image p u)

    programProp9 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program9 U V image)
    programProp9 U V propV image =
      isPropΣ {A = Program8 U V image} {B = Layer9 U V image}
        (programProp8 U V propV image) (layerProp9 U V propV image)

    totalProp9 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram9 U V)
    totalProp9 U V propV = isPropΣ {A = Image U V} {B = Program9 U V}
      (imageProp U V propV) (programProp9 U V propV)

  abstract
    canonicalProgram9 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program9 U V image
    canonicalProgram9 U V propV image = program9 {U = U} {V = V} {image = image}
      (canonicalProgram8 U V propV image)
      (λ p r u → totalProp8 (Below p) V propV
        (SourceProgram9 U V image (canonicalProgram8 U V propV image) p u)
        (TargetProgram9 U V image p u))
  canonicalTotal9 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram9 U V
  canonicalTotal9 U V propV image = image , canonicalProgram9 U V propV image

  restrictProgram9 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program9 V W image → Program9 U W (restrictImage {U = U} {V = V} {W = W} j image)
  restrictProgram9 {U = U} {V = V} {W = W} j image program =
    program9 {U = U} {V = W} {image = restrictImage {U = U} {V = V} {W = W} j image}
      (restrictProgram8 {U = U} {V = V} {W = W} j image
        (lowerProgram9 {U = V} {V = W} {image = image} program))
      (λ p r u → cellProgram9 {U = V} {V = W} {image = image} program p r
        (mapCertificate {U = U} {V = V} j {p = p} u))
  restrictTotal9 : {U V : Region} {W : Ambient} → Include U V → TotalProgram9 V W → TotalProgram9 U W
  restrictTotal9 {U = U} {V = V} {W = W} j pair =
    restrictImage {U = U} {V = V} {W = W} j (fst pair) ,
    restrictProgram9 {U = U} {V = V} {W = W} j (fst pair) (snd pair)

  mapProgram9 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program9 U V image → Program9 U W (composeImage {U = U} {V = V} {W = W} k image)
  mapProgram9 {U = U} {V = V} {W = W} k image program =
    program9 {U = U} {V = W} {image = composeImage {U = U} {V = V} {W = W} k image}
      (mapProgram8 {U = U} {V = V} {W = W} k image
        (lowerProgram9 {U = U} {V = V} {image = image} program))
      (λ p r u → cong (mapTotal8 {U = Below p} {V = V} {W = W} k)
        (cellProgram9 {U = U} {V = V} {image = image} program p r u))
  mapTotal9 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram9 U V → TotalProgram9 U W
  mapTotal9 {U = U} {V = V} {W = W} k pair =
    composeImage {U = U} {V = V} {W = W} k (fst pair) ,
    mapProgram9 {U = U} {V = V} {W = W} k (fst pair) (snd pair)

  canonicalRestrict9 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal9 {U = U} {V = V} {W = W} j (canonicalTotal9 V W propW image) ≡
    canonicalTotal9 U W propW (restrictImage {U = U} {V = V} {W = W} j image)
  canonicalRestrict9 {U = U} j W propW image = totalProp9 U W propW _ _

  programContr9 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program9 U V image)
  programContr9 U V propV image = canonicalProgram9 U V propV image ,
    programProp9 U V propV image (canonicalProgram9 U V propV image)
