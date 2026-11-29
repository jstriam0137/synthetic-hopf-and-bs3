{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData7 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData6 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program6; TotalProgram6; programProp6; totalProp6; canonicalProgram6; canonicalTotal6; restrictProgram6; restrictTotal6; mapProgram6; mapTotal6)
  open Previous public

  Layer7 : (U : Region) (V : Ambient) (image : Image U V) → Program6 U V image → Type ℓ
  Layer7 U V image lower = (p : C) → rank p ≡ 6 → (u : Certificate U p) →
    Path (TotalProgram6 (Below p) V)
      (directImage image u , restrictProgram6 (includeFaces u) image lower)
      (mapTotal6 (cellInclusion image u)
        (canonicalTotal6 (Below p) (T p) (propT p) (insideImage p)))

  Program7 : (U : Region) (V : Ambient) (image : Image U V) → Type ℓ
  Program7 U V image = Σ (Program6 U V image) (Layer7 U V image)

  program7 : {U : Region} {V : Ambient} {image : Image U V}
    (lower : Program6 U V image) → Layer7 U V image lower → Program7 U V image
  program7 lower cells = lower , cells
  lowerProgram7 : {U : Region} {V : Ambient} {image : Image U V} →
    Program7 U V image → Program6 U V image
  lowerProgram7 = fst
  cellProgram7 : {U : Region} {V : Ambient} {image : Image U V}
    (program : Program7 U V image) → Layer7 U V image (lowerProgram7 program)
  cellProgram7 = snd

  TotalProgram7 : Region → Ambient → Type ℓ
  TotalProgram7 U V = Σ (Image U V) (Program7 U V)

  abstract
    layerProp7 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program6 U V image) → isProp (Layer7 U V image lower)
    layerProp7 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp6 (Below p) V propV) _ _

    programProp7 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program7 U V image)
    programProp7 U V propV image a b i = program7
      (lowPath i)
      (isProp→PathP (λ j → layerProp7 U V propV image (lowPath j))
        (cellProgram7 a) (cellProgram7 b) i)
      where
      lowPath : lowerProgram7 a ≡ lowerProgram7 b
      lowPath = programProp6 U V propV image (lowerProgram7 a) (lowerProgram7 b)

    totalProp7 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram7 U V)
    totalProp7 U V propV = isPropΣ (imageProp U V propV) (programProp7 U V propV)

  abstract
    canonicalProgram7 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program7 U V image
    canonicalProgram7 U V propV image = program7
      (canonicalProgram6 U V propV image)
      (λ p r u → totalProp6 (Below p) V propV _ _)
  canonicalTotal7 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram7 U V
  canonicalTotal7 U V propV image = image , canonicalProgram7 U V propV image

  restrictProgram7 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program7 V W image → Program7 U W (restrictImage j image)
  restrictProgram7 j image program = program7
    (restrictProgram6 j image (lowerProgram7 program))
    (λ p r u → cellProgram7 program p r (mapCertificate j u))
  restrictTotal7 : {U V : Region} {W : Ambient} → Include U V → TotalProgram7 V W → TotalProgram7 U W
  restrictTotal7 j pair = restrictImage j (fst pair) , restrictProgram7 j (fst pair) (snd pair)

  mapProgram7 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program7 U V image → Program7 U W (composeImage k image)
  mapProgram7 k image program = program7
    (mapProgram6 k image (lowerProgram7 program))
    (λ p r u → cong (mapTotal6 k) (cellProgram7 program p r u))
  mapTotal7 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram7 U V → TotalProgram7 U W
  mapTotal7 k pair = composeImage k (fst pair) , mapProgram7 k (fst pair) (snd pair)

  mapCompose7 : {U : Region} {V W Z : Ambient} (k : Inc V W) (l : Inc W Z)
    (pair : TotalProgram7 U V) →
    mapTotal7 l (mapTotal7 k pair) ≡ mapTotal7 (λ d v → l d (k d v)) pair
  mapCompose7 k l pair = refl
  restrictCompose7 : {U V W : Region} {Z : Ambient} (j : Include U V) (k : Include V W)
    (pair : TotalProgram7 W Z) →
    restrictTotal7 j (restrictTotal7 k pair) ≡ restrictTotal7 (λ p u → k p (j p u)) pair
  restrictCompose7 j k pair = refl
  mapRestrict7 : {U V : Region} {W Z : Ambient} (j : Include U V) (k : Inc W Z)
    (pair : TotalProgram7 V W) →
    mapTotal7 k (restrictTotal7 j pair) ≡ restrictTotal7 j (mapTotal7 k pair)
  mapRestrict7 j k pair = refl

  canonicalRestrict7 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal7 j (canonicalTotal7 V W propW image) ≡
    canonicalTotal7 U W propW (restrictImage j image)
  canonicalRestrict7 {U = U} j W propW image = totalProp7 U W propW _ _

  programContr7 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program7 U V image)
  programContr7 U V propV image = canonicalProgram7 U V propV image ,
    programProp7 U V propV image (canonicalProgram7 U V propV image)
