{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData4 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData3 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program3; TotalProgram3; programProp3; totalProp3; canonicalProgram3; canonicalTotal3; restrictProgram3; restrictTotal3; mapProgram3; mapTotal3)
  open Previous public

  Layer4 : (U : Region) (V : Ambient) (image : Image U V) → Program3 U V image → Type ℓ
  Layer4 U V image lower = (p : C) → rank p ≡ 3 → (u : Certificate U p) →
    Path (TotalProgram3 (Below p) V)
      (directImage image u , restrictProgram3 (includeFaces u) image lower)
      (mapTotal3 (cellInclusion image u)
        (canonicalTotal3 (Below p) (T p) (propT p) (insideImage p)))

  record Program4 (U : Region) (V : Ambient) (image : Image U V) : Type ℓ where
    constructor program4
    field
      lowerProgram4 : Program3 U V image
      cellProgram4 : Layer4 U V image lowerProgram4
  open Program4 public

  TotalProgram4 : Region → Ambient → Type ℓ
  TotalProgram4 U V = Σ (Image U V) (Program4 U V)

  abstract
    layerProp4 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program3 U V image) → isProp (Layer4 U V image lower)
    layerProp4 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp3 (Below p) V propV) _ _

    programProp4 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program4 U V image)
    programProp4 U V propV image a b i = program4
      (lowPath i)
      (isProp→PathP (λ j → layerProp4 U V propV image (lowPath j))
        (cellProgram4 a) (cellProgram4 b) i)
      where
      lowPath : lowerProgram4 a ≡ lowerProgram4 b
      lowPath = programProp3 U V propV image (lowerProgram4 a) (lowerProgram4 b)

    totalProp4 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram4 U V)
    totalProp4 U V propV = isPropΣ (imageProp U V propV) (programProp4 U V propV)

  abstract
    canonicalProgram4 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program4 U V image
    canonicalProgram4 U V propV image = program4
      (canonicalProgram3 U V propV image)
      (λ p r u → totalProp3 (Below p) V propV _ _)
  canonicalTotal4 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram4 U V
  canonicalTotal4 U V propV image = image , canonicalProgram4 U V propV image

  restrictProgram4 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program4 V W image → Program4 U W (restrictImage j image)
  restrictProgram4 j image program = program4
    (restrictProgram3 j image (lowerProgram4 program))
    (λ p r u → cellProgram4 program p r (mapCertificate j u))
  restrictTotal4 : {U V : Region} {W : Ambient} → Include U V → TotalProgram4 V W → TotalProgram4 U W
  restrictTotal4 j pair = restrictImage j (fst pair) , restrictProgram4 j (fst pair) (snd pair)

  mapProgram4 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program4 U V image → Program4 U W (composeImage k image)
  mapProgram4 k image program = program4
    (mapProgram3 k image (lowerProgram4 program))
    (λ p r u → cong (mapTotal3 k) (cellProgram4 program p r u))
  mapTotal4 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram4 U V → TotalProgram4 U W
  mapTotal4 k pair = composeImage k (fst pair) , mapProgram4 k (fst pair) (snd pair)

  mapCompose4 : {U : Region} {V W Z : Ambient} (k : Inc V W) (l : Inc W Z)
    (pair : TotalProgram4 U V) →
    mapTotal4 l (mapTotal4 k pair) ≡ mapTotal4 (λ d v → l d (k d v)) pair
  mapCompose4 k l pair = refl
  restrictCompose4 : {U V W : Region} {Z : Ambient} (j : Include U V) (k : Include V W)
    (pair : TotalProgram4 W Z) →
    restrictTotal4 j (restrictTotal4 k pair) ≡ restrictTotal4 (λ p u → k p (j p u)) pair
  restrictCompose4 j k pair = refl
  mapRestrict4 : {U V : Region} {W Z : Ambient} (j : Include U V) (k : Inc W Z)
    (pair : TotalProgram4 V W) →
    mapTotal4 k (restrictTotal4 j pair) ≡ restrictTotal4 j (mapTotal4 k pair)
  mapRestrict4 j k pair = refl

  canonicalRestrict4 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal4 j (canonicalTotal4 V W propW image) ≡
    canonicalTotal4 U W propW (restrictImage j image)
  canonicalRestrict4 {U = U} j W propW image = totalProp4 U W propW _ _

  programContr4 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program4 U V image)
  programContr4 U V propV image = canonicalProgram4 U V propV image ,
    programProp4 U V propV image (canonicalProgram4 U V propV image)
