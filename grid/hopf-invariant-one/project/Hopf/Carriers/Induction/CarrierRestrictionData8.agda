{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData8 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData7 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program7; TotalProgram7; programProp7; totalProp7; canonicalProgram7; canonicalTotal7; restrictProgram7; restrictTotal7; mapProgram7; mapTotal7)
  open Previous public

  Layer8 : (U : Region) (V : Ambient) (image : Image U V) → Program7 U V image → Type ℓ
  Layer8 U V image lower = (p : C) → rank p ≡ 7 → (u : Certificate U p) →
    Path (TotalProgram7 (Below p) V)
      (directImage image u , restrictProgram7 (includeFaces u) image lower)
      (mapTotal7 (cellInclusion image u)
        (canonicalTotal7 (Below p) (T p) (propT p) (insideImage p)))

  Program8 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program8 U V image = Σ (Program7 U V image) (Layer8 U V image)

  program8 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program7 U V image) → Layer8 U V image lower → Program8 U V image
  program8 lower cells = lower , cells
  lowerProgram8 : {U : Region} {V : Ambient} {image : Image U V} →
    Program8 U V image → Program7 U V image
  lowerProgram8 = fst
  cellProgram8 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program8 U V image) → Layer8 U V image (lowerProgram8 program)
  cellProgram8 = snd

  TotalProgram8 : Region → Ambient → Type ℓ
  TotalProgram8 U V = Σ (Image U V) (Program8 U V)

  abstract
    layerProp8 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program7 U V image) → isProp (Layer8 U V image lower)
    layerProp8 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp7 (Below p) V propV) _ _

    programProp8 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program8 U V image)
    programProp8 U V propV image a b i = program8
      (lowPath i)
      (isProp→PathP (λ j → layerProp8 U V propV image (lowPath j))
        (cellProgram8 a) (cellProgram8 b) i)
      where
      lowPath : lowerProgram8 a ≡ lowerProgram8 b
      lowPath = programProp7 U V propV image (lowerProgram8 a) (lowerProgram8 b)

    totalProp8 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram8 U V)
    totalProp8 U V propV = isPropΣ (imageProp U V propV) (programProp8 U V propV)

  abstract
    canonicalProgram8 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program8 U V image
    canonicalProgram8 U V propV image = program8
      (canonicalProgram7 U V propV image)
      (λ p r u → totalProp7 (Below p) V propV _ _)
  canonicalTotal8 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram8 U V
  canonicalTotal8 U V propV image = image , canonicalProgram8 U V propV image

  restrictProgram8 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program8 V W image → Program8 U W (restrictImage j image)
  restrictProgram8 j image program = program8
    (restrictProgram7 j image (lowerProgram8 program))
    (λ p r u → cellProgram8 program p r (mapCertificate j u))
  restrictTotal8 : {U V : Region} {W : Ambient} → Include U V → TotalProgram8 V W → TotalProgram8 U W
  restrictTotal8 j pair = restrictImage j (fst pair) , restrictProgram8 j (fst pair) (snd pair)

  mapProgram8 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program8 U V image → Program8 U W (composeImage k image)
  mapProgram8 k image program = program8
    (mapProgram7 k image (lowerProgram8 program))
    (λ p r u → cong (mapTotal7 k) (cellProgram8 program p r u))
  mapTotal8 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram8 U V → TotalProgram8 U W
  mapTotal8 k pair = composeImage k (fst pair) , mapProgram8 k (fst pair) (snd pair)

  mapCompose8 : {U : Region} {V W Z : Ambient} (k : Inc V W) (l : Inc W Z)
    (pair : TotalProgram8 U V) →
    mapTotal8 l (mapTotal8 k pair) ≡ mapTotal8 (λ d v → l d (k d v)) pair
  mapCompose8 k l pair = refl
  restrictCompose8 : {U V W : Region} {Z : Ambient} (j : Include U V) (k : Include V W)
    (pair : TotalProgram8 W Z) →
    restrictTotal8 j (restrictTotal8 k pair) ≡ restrictTotal8 (λ p u → k p (j p u)) pair
  restrictCompose8 j k pair = refl
  mapRestrict8 : {U V : Region} {W Z : Ambient} (j : Include U V) (k : Inc W Z)
    (pair : TotalProgram8 V W) →
    mapTotal8 k (restrictTotal8 j pair) ≡ restrictTotal8 j (mapTotal8 k pair)
  mapRestrict8 j k pair = refl

  canonicalRestrict8 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal8 j (canonicalTotal8 V W propW image) ≡
    canonicalTotal8 U W propW (restrictImage j image)
  canonicalRestrict8 {U = U} j W propW image = totalProp8 U W propW _ _

  programContr8 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program8 U V image)
  programContr8 U V propV image = canonicalProgram8 U V propV image ,
    programProp8 U V propV image (canonicalProgram8 U V propV image)
