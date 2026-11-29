{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData3 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData2 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program2; TotalProgram2; programProp2; totalProp2; canonicalProgram2; canonicalTotal2; restrictProgram2; restrictTotal2; mapProgram2; mapTotal2)
  open Previous public

  Layer3 : (U : Region) (V : Ambient) (image : Image U V) → Program2 U V image → Type ℓ
  Layer3 U V image lower = (p : C) → rank p ≡ 2 → (u : Certificate U p) →
    Path (TotalProgram2 (Below p) V)
      (directImage image u , restrictProgram2 (includeFaces u) image lower)
      (mapTotal2 (cellInclusion image u)
        (canonicalTotal2 (Below p) (T p) (propT p) (insideImage p)))

  record Program3 (U : Region) (V : Ambient) (image : Image U V) : Type ℓ where
    constructor program3
    field
      lowerProgram3 : Program2 U V image
      cellProgram3 : Layer3 U V image lowerProgram3
  open Program3 public

  TotalProgram3 : Region → Ambient → Type ℓ
  TotalProgram3 U V = Σ (Image U V) (Program3 U V)

  abstract
    layerProp3 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program2 U V image) → isProp (Layer3 U V image lower)
    layerProp3 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp2 (Below p) V propV) _ _

    programProp3 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program3 U V image)
    programProp3 U V propV image a b i = program3
      (lowPath i)
      (isProp→PathP (λ j → layerProp3 U V propV image (lowPath j))
        (cellProgram3 a) (cellProgram3 b) i)
      where
      lowPath : lowerProgram3 a ≡ lowerProgram3 b
      lowPath = programProp2 U V propV image (lowerProgram3 a) (lowerProgram3 b)

    totalProp3 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram3 U V)
    totalProp3 U V propV = isPropΣ (imageProp U V propV) (programProp3 U V propV)

  abstract
    canonicalProgram3 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program3 U V image
    canonicalProgram3 U V propV image = program3
      (canonicalProgram2 U V propV image)
      (λ p r u → totalProp2 (Below p) V propV _ _)
  canonicalTotal3 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram3 U V
  canonicalTotal3 U V propV image = image , canonicalProgram3 U V propV image

  restrictProgram3 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program3 V W image → Program3 U W (restrictImage j image)
  restrictProgram3 j image program = program3
    (restrictProgram2 j image (lowerProgram3 program))
    (λ p r u → cellProgram3 program p r (mapCertificate j u))
  restrictTotal3 : {U V : Region} {W : Ambient} → Include U V → TotalProgram3 V W → TotalProgram3 U W
  restrictTotal3 j pair = restrictImage j (fst pair) , restrictProgram3 j (fst pair) (snd pair)

  mapProgram3 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program3 U V image → Program3 U W (composeImage k image)
  mapProgram3 k image program = program3
    (mapProgram2 k image (lowerProgram3 program))
    (λ p r u → cong (mapTotal2 k) (cellProgram3 program p r u))
  mapTotal3 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram3 U V → TotalProgram3 U W
  mapTotal3 k pair = composeImage k (fst pair) , mapProgram3 k (fst pair) (snd pair)

  mapCompose3 : {U : Region} {V W Z : Ambient} (k : Inc V W) (l : Inc W Z)
    (pair : TotalProgram3 U V) →
    mapTotal3 l (mapTotal3 k pair) ≡ mapTotal3 (λ d v → l d (k d v)) pair
  mapCompose3 k l pair = refl
  restrictCompose3 : {U V W : Region} {Z : Ambient} (j : Include U V) (k : Include V W)
    (pair : TotalProgram3 W Z) →
    restrictTotal3 j (restrictTotal3 k pair) ≡ restrictTotal3 (λ p u → k p (j p u)) pair
  restrictCompose3 j k pair = refl
  mapRestrict3 : {U V : Region} {W Z : Ambient} (j : Include U V) (k : Inc W Z)
    (pair : TotalProgram3 V W) →
    mapTotal3 k (restrictTotal3 j pair) ≡ restrictTotal3 j (mapTotal3 k pair)
  mapRestrict3 j k pair = refl

  canonicalRestrict3 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal3 j (canonicalTotal3 V W propW image) ≡
    canonicalTotal3 U W propW (restrictImage j image)
  canonicalRestrict3 {U = U} j W propW image = totalProp3 U W propW _ _

  programContr3 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program3 U V image)
  programContr3 U V propV image = canonicalProgram3 U V propV image ,
    programProp3 U V propV image (canonicalProgram3 U V propV image)
