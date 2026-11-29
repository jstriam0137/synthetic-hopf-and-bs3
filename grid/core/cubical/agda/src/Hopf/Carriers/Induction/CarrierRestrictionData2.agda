{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData2 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData1 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program1; TotalProgram1; programProp1; totalProp1; canonicalProgram1; canonicalTotal1; restrictProgram1; restrictTotal1; mapProgram1; mapTotal1)
  open Previous public

  Layer2 : (U : Region) (V : Ambient) (image : Image U V) → Program1 U V image → Type ℓ
  Layer2 U V image lower = (p : C) → rank p ≡ 1 → (u : Certificate U p) →
    Path (TotalProgram1 (Below p) V)
      (directImage image u , restrictProgram1 (includeFaces u) image lower)
      (mapTotal1 (cellInclusion image u)
        (canonicalTotal1 (Below p) (T p) (propT p) (insideImage p)))

  record Program2 (U : Region) (V : Ambient) (image : Image U V) : Type ℓ where
    constructor program2
    field
      lowerProgram2 : Program1 U V image
      cellProgram2 : Layer2 U V image lowerProgram2
  open Program2 public

  TotalProgram2 : Region → Ambient → Type ℓ
  TotalProgram2 U V = Σ (Image U V) (Program2 U V)

  abstract
    layerProp2 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program1 U V image) → isProp (Layer2 U V image lower)
    layerProp2 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp1 (Below p) V propV) _ _

    programProp2 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program2 U V image)
    programProp2 U V propV image a b i = program2
      (lowPath i)
      (isProp→PathP (λ j → layerProp2 U V propV image (lowPath j))
        (cellProgram2 a) (cellProgram2 b) i)
      where
      lowPath : lowerProgram2 a ≡ lowerProgram2 b
      lowPath = programProp1 U V propV image (lowerProgram2 a) (lowerProgram2 b)

    totalProp2 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram2 U V)
    totalProp2 U V propV = isPropΣ (imageProp U V propV) (programProp2 U V propV)

  abstract
    canonicalProgram2 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program2 U V image
    canonicalProgram2 U V propV image = program2
      (canonicalProgram1 U V propV image)
      (λ p r u → totalProp1 (Below p) V propV _ _)
  canonicalTotal2 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram2 U V
  canonicalTotal2 U V propV image = image , canonicalProgram2 U V propV image

  restrictProgram2 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program2 V W image → Program2 U W (restrictImage j image)
  restrictProgram2 j image program = program2
    (restrictProgram1 j image (lowerProgram2 program))
    (λ p r u → cellProgram2 program p r (mapCertificate j u))
  restrictTotal2 : {U V : Region} {W : Ambient} → Include U V → TotalProgram2 V W → TotalProgram2 U W
  restrictTotal2 j pair = restrictImage j (fst pair) , restrictProgram2 j (fst pair) (snd pair)

  mapProgram2 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program2 U V image → Program2 U W (composeImage k image)
  mapProgram2 k image program = program2
    (mapProgram1 k image (lowerProgram2 program))
    (λ p r u → cong (mapTotal1 k) (cellProgram2 program p r u))
  mapTotal2 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram2 U V → TotalProgram2 U W
  mapTotal2 k pair = composeImage k (fst pair) , mapProgram2 k (fst pair) (snd pair)

  mapCompose2 : {U : Region} {V W Z : Ambient} (k : Inc V W) (l : Inc W Z)
    (pair : TotalProgram2 U V) →
    mapTotal2 l (mapTotal2 k pair) ≡ mapTotal2 (λ d v → l d (k d v)) pair
  mapCompose2 k l pair = refl
  restrictCompose2 : {U V W : Region} {Z : Ambient} (j : Include U V) (k : Include V W)
    (pair : TotalProgram2 W Z) →
    restrictTotal2 j (restrictTotal2 k pair) ≡ restrictTotal2 (λ p u → k p (j p u)) pair
  restrictCompose2 j k pair = refl
  mapRestrict2 : {U V : Region} {W Z : Ambient} (j : Include U V) (k : Inc W Z)
    (pair : TotalProgram2 V W) →
    mapTotal2 k (restrictTotal2 j pair) ≡ restrictTotal2 j (mapTotal2 k pair)
  mapRestrict2 j k pair = refl

  canonicalRestrict2 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal2 j (canonicalTotal2 V W propW image) ≡
    canonicalTotal2 U W propW (restrictImage j image)
  canonicalRestrict2 {U = U} j W propW image = totalProp2 U W propW _ _

  programContr2 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program2 U V image)
  programContr2 U V propV image = canonicalProgram2 U V propV image ,
    programProp2 U V propV image (canonicalProgram2 U V propV image)
