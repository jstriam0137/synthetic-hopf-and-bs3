{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData6 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData5 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program5; TotalProgram5; programProp5; totalProp5; canonicalProgram5; canonicalTotal5; restrictProgram5; restrictTotal5; mapProgram5; mapTotal5)
  open Previous public

  Layer6 : (U : Region) (V : Ambient) (image : Image U V) → Program5 U V image → Type ℓ
  Layer6 U V image lower = (p : C) → rank p ≡ 5 → (u : Certificate U p) →
    Path (TotalProgram5 (Below p) V)
      (directImage image u , restrictProgram5 (includeFaces u) image lower)
      (mapTotal5 (cellInclusion image u)
        (canonicalTotal5 (Below p) (T p) (propT p) (insideImage p)))

  record Program6 (U : Region) (V : Ambient) (image : Image U V) : Type ℓ where
    constructor program6
    field
      lowerProgram6 : Program5 U V image
      cellProgram6 : Layer6 U V image lowerProgram6
  open Program6 public

  TotalProgram6 : Region → Ambient → Type ℓ
  TotalProgram6 U V = Σ (Image U V) (Program6 U V)

  abstract
    layerProp6 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program5 U V image) → isProp (Layer6 U V image lower)
    layerProp6 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp5 (Below p) V propV) _ _

    programProp6 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program6 U V image)
    programProp6 U V propV image a b i = program6
      (lowPath i)
      (isProp→PathP (λ j → layerProp6 U V propV image (lowPath j))
        (cellProgram6 a) (cellProgram6 b) i)
      where
      lowPath : lowerProgram6 a ≡ lowerProgram6 b
      lowPath = programProp5 U V propV image (lowerProgram6 a) (lowerProgram6 b)

    totalProp6 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram6 U V)
    totalProp6 U V propV = isPropΣ (imageProp U V propV) (programProp6 U V propV)

  abstract
    canonicalProgram6 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program6 U V image
    canonicalProgram6 U V propV image = program6
      (canonicalProgram5 U V propV image)
      (λ p r u → totalProp5 (Below p) V propV _ _)
  canonicalTotal6 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram6 U V
  canonicalTotal6 U V propV image = image , canonicalProgram6 U V propV image

  restrictProgram6 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program6 V W image → Program6 U W (restrictImage j image)
  restrictProgram6 j image program = program6
    (restrictProgram5 j image (lowerProgram6 program))
    (λ p r u → cellProgram6 program p r (mapCertificate j u))
  restrictTotal6 : {U V : Region} {W : Ambient} → Include U V → TotalProgram6 V W → TotalProgram6 U W
  restrictTotal6 j pair = restrictImage j (fst pair) , restrictProgram6 j (fst pair) (snd pair)

  mapProgram6 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program6 U V image → Program6 U W (composeImage k image)
  mapProgram6 k image program = program6
    (mapProgram5 k image (lowerProgram6 program))
    (λ p r u → cong (mapTotal5 k) (cellProgram6 program p r u))
  mapTotal6 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram6 U V → TotalProgram6 U W
  mapTotal6 k pair = composeImage k (fst pair) , mapProgram6 k (fst pair) (snd pair)

  mapCompose6 : {U : Region} {V W Z : Ambient} (k : Inc V W) (l : Inc W Z)
    (pair : TotalProgram6 U V) →
    mapTotal6 l (mapTotal6 k pair) ≡ mapTotal6 (λ d v → l d (k d v)) pair
  mapCompose6 k l pair = refl
  restrictCompose6 : {U V W : Region} {Z : Ambient} (j : Include U V) (k : Include V W)
    (pair : TotalProgram6 W Z) →
    restrictTotal6 j (restrictTotal6 k pair) ≡ restrictTotal6 (λ p u → k p (j p u)) pair
  restrictCompose6 j k pair = refl
  mapRestrict6 : {U V : Region} {W Z : Ambient} (j : Include U V) (k : Inc W Z)
    (pair : TotalProgram6 V W) →
    mapTotal6 k (restrictTotal6 j pair) ≡ restrictTotal6 j (mapTotal6 k pair)
  mapRestrict6 j k pair = refl

  canonicalRestrict6 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal6 j (canonicalTotal6 V W propW image) ≡
    canonicalTotal6 U W propW (restrictImage j image)
  canonicalRestrict6 {U = U} j W propW image = totalProp6 U W propW _ _

  programContr6 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program6 U V image)
  programContr6 U V propV image = canonicalProgram6 U V propV image ,
    programProp6 U V propV image (canonicalProgram6 U V propV image)
