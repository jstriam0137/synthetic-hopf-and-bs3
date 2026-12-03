{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionData11 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataInterface10 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program10; TotalProgram10; programProp10; totalProp10; canonicalProgram10; canonicalTotal10; restrictProgram10; restrictTotal10; mapProgram10; mapTotal10; mapCell10)
  open Previous public

  SourceProgram11 : (U : Region) (V : Ambient) (image : Image U V)
    (lower : Program10 U V image) (p : C) (u : Certificate U p) → TotalProgram10 (Below p) V
  SourceProgram11 U V image lower p u =
    directImage {U = U} {V = V} image {p = p} u ,
    restrictProgram10 {U = Below p} {V = U} {W = V}
      (includeFaces {U = U} {p = p} u) image lower

  TargetProgram11 : (U : Region) (V : Ambient) (image : Image U V)
    (p : C) (u : Certificate U p) → TotalProgram10 (Below p) V
  TargetProgram11 U V image p u =
    mapTotal10 {U = Below p} {V = T p} {W = V}
      (cellInclusion {U = U} {V = V} image {p = p} u)
      (canonicalTotal10 (Below p) (T p) (propT p) (insideImage p))

  Layer11 : (U : Region) (V : Ambient) (image : Image U V) → Program10 U V image → Type ℓ
  Layer11 U V image lower = (p : C) → rank p ≡ 10 → (u : Certificate U p) →
    SourceProgram11 U V image lower p u ≡ TargetProgram11 U V image p u

  Program11 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program11 U V image = Σ (Program10 U V image) (Layer11 U V image)

  program11 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program10 U V image) → Layer11 U V image lower → Program11 U V image
  program11 lower cells = lower , cells
  lowerProgram11 : {U : Region} {V : Ambient} {image : Image U V} →
    Program11 U V image → Program10 U V image
  lowerProgram11 = fst
  cellProgram11 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program11 U V image) →
    Layer11 U V image (lowerProgram11 {U = U} {V = V} {image = image} program)
  cellProgram11 = snd

  TotalProgram11 : Region → Ambient → Type ℓ
  TotalProgram11 U V = Σ (Image U V) (Program11 U V)

  abstract
    layerProp11 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program10 U V image) → isProp (Layer11 U V image lower)
    layerProp11 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp10 (Below p) V propV)
        (SourceProgram11 U V image lower p u) (TargetProgram11 U V image p u)

    programProp11 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program11 U V image)
    programProp11 U V propV image =
      isPropΣ {A = Program10 U V image} {B = Layer11 U V image}
        (programProp10 U V propV image) (layerProp11 U V propV image)

    totalProp11 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram11 U V)
    totalProp11 U V propV = isPropΣ {A = Image U V} {B = Program11 U V}
      (imageProp U V propV) (programProp11 U V propV)

  abstract
    canonicalProgram11 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program11 U V image
    canonicalProgram11 U V propV image = program11 {U = U} {V = V} {image = image}
      (canonicalProgram10 U V propV image)
      (λ p r u → totalProp10 (Below p) V propV
        (SourceProgram11 U V image (canonicalProgram10 U V propV image) p u)
        (TargetProgram11 U V image p u))
  canonicalTotal11 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram11 U V
  canonicalTotal11 U V propV image = image , canonicalProgram11 U V propV image

  restrictProgram11 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program11 V W image → Program11 U W (restrictImage {U = U} {V = V} {W = W} j image)
  restrictProgram11 {U = U} {V = V} {W = W} j image program =
    program11 {U = U} {V = W} {image = restrictImage {U = U} {V = V} {W = W} j image}
      (restrictProgram10 {U = U} {V = V} {W = W} j image
        (lowerProgram11 {U = V} {V = W} {image = image} program))
      (λ p r u → cellProgram11 {U = V} {V = W} {image = image} program p r
        (mapCertificate {U = U} {V = V} j {p = p} u))
  restrictTotal11 : {U V : Region} {W : Ambient} → Include U V → TotalProgram11 V W → TotalProgram11 U W
  restrictTotal11 {U = U} {V = V} {W = W} j pair =
    restrictImage {U = U} {V = V} {W = W} j (fst pair) ,
    restrictProgram11 {U = U} {V = V} {W = W} j (fst pair) (snd pair)

  mapProgram11 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program11 U V image → Program11 U W (composeImage {U = U} {V = V} {W = W} k image)
  mapProgram11 {U = U} {V = V} {W = W} k image program =
    program11 {U = U} {V = W} {image = composeImage {U = U} {V = V} {W = W} k image}
      (mapProgram10 {U = U} {V = V} {W = W} k image
        (lowerProgram11 {U = U} {V = V} {image = image} program))
      (λ p r u → Previous.mapCell10 U V W k
        (image , lowerProgram11 {U = U} {V = V} {image = image} program) p u
        (cellProgram11 {U = U} {V = V} {image = image} program p r u))
  mapTotal11 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram11 U V → TotalProgram11 U W
  mapTotal11 {U = U} {V = V} {W = W} k pair =
    composeImage {U = U} {V = V} {W = W} k (fst pair) ,
    mapProgram11 {U = U} {V = V} {W = W} k (fst pair) (snd pair)

  canonicalRestrict11 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal11 {U = U} {V = V} {W = W} j (canonicalTotal11 V W propW image) ≡
    canonicalTotal11 U W propW (restrictImage {U = U} {V = V} {W = W} j image)
  canonicalRestrict11 {U = U} j W propW image = totalProp11 U W propW _ _

  programContr11 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program11 U V image)
  programContr11 U V propV image = canonicalProgram11 U V propV image ,
    programProp11 U V propV image (canonicalProgram11 U V propV image)
