{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData5 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData4 as PreviousPrograms

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Previous = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program4; TotalProgram4; programProp4; totalProp4; canonicalProgram4; canonicalTotal4; restrictProgram4; restrictTotal4; mapProgram4; mapTotal4)
  open Previous public

  Layer5 : (U : Region) (V : Ambient) (image : Image U V) → Program4 U V image → Type ℓ
  Layer5 U V image lower = (p : C) → rank p ≡ 4 → (u : Certificate U p) →
    Path (TotalProgram4 (Below p) V)
      (directImage image u , restrictProgram4 (includeFaces u) image lower)
      (mapTotal4 (cellInclusion image u)
        (canonicalTotal4 (Below p) (T p) (propT p) (insideImage p)))

  record Program5 (U : Region) (V : Ambient) (image : Image U V) : Type ℓ where
    constructor program5
    field
      lowerProgram5 : Program4 U V image
      cellProgram5 : Layer5 U V image lowerProgram5
  open Program5 public

  TotalProgram5 : Region → Ambient → Type ℓ
  TotalProgram5 U V = Σ (Image U V) (Program5 U V)

  abstract
    layerProp5 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) (lower : Program4 U V image) → isProp (Layer5 U V image lower)
    layerProp5 U V propV image lower = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (totalProp4 (Below p) V propV) _ _

    programProp5 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → isProp (Program5 U V image)
    programProp5 U V propV image a b i = program5
      (lowPath i)
      (isProp→PathP (λ j → layerProp5 U V propV image (lowPath j))
        (cellProgram5 a) (cellProgram5 b) i)
      where
      lowPath : lowerProgram5 a ≡ lowerProgram5 b
      lowPath = programProp4 U V propV image (lowerProgram5 a) (lowerProgram5 b)

    totalProp5 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram5 U V)
    totalProp5 U V propV = isPropΣ (imageProp U V propV) (programProp5 U V propV)

  abstract
    canonicalProgram5 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program5 U V image
    canonicalProgram5 U V propV image = program5
      (canonicalProgram4 U V propV image)
      (λ p r u → totalProp4 (Below p) V propV _ _)
  canonicalTotal5 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram5 U V
  canonicalTotal5 U V propV image = image , canonicalProgram5 U V propV image

  restrictProgram5 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program5 V W image → Program5 U W (restrictImage j image)
  restrictProgram5 j image program = program5
    (restrictProgram4 j image (lowerProgram5 program))
    (λ p r u → cellProgram5 program p r (mapCertificate j u))
  restrictTotal5 : {U V : Region} {W : Ambient} → Include U V → TotalProgram5 V W → TotalProgram5 U W
  restrictTotal5 j pair = restrictImage j (fst pair) , restrictProgram5 j (fst pair) (snd pair)

  mapProgram5 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program5 U V image → Program5 U W (composeImage k image)
  mapProgram5 k image program = program5
    (mapProgram4 k image (lowerProgram5 program))
    (λ p r u → cong (mapTotal4 k) (cellProgram5 program p r u))
  mapTotal5 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram5 U V → TotalProgram5 U W
  mapTotal5 k pair = composeImage k (fst pair) , mapProgram5 k (fst pair) (snd pair)

  mapCompose5 : {U : Region} {V W Z : Ambient} (k : Inc V W) (l : Inc W Z)
    (pair : TotalProgram5 U V) →
    mapTotal5 l (mapTotal5 k pair) ≡ mapTotal5 (λ d v → l d (k d v)) pair
  mapCompose5 k l pair = refl
  restrictCompose5 : {U V W : Region} {Z : Ambient} (j : Include U V) (k : Include V W)
    (pair : TotalProgram5 W Z) →
    restrictTotal5 j (restrictTotal5 k pair) ≡ restrictTotal5 (λ p u → k p (j p u)) pair
  restrictCompose5 j k pair = refl
  mapRestrict5 : {U V : Region} {W Z : Ambient} (j : Include U V) (k : Inc W Z)
    (pair : TotalProgram5 V W) →
    mapTotal5 k (restrictTotal5 j pair) ≡ restrictTotal5 j (mapTotal5 k pair)
  mapRestrict5 j k pair = refl

  canonicalRestrict5 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    restrictTotal5 j (canonicalTotal5 V W propW image) ≡
    canonicalTotal5 U W propW (restrictImage j image)
  canonicalRestrict5 {U = U} j W propW image = totalProp5 U W propW _ _

  programContr5 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isContr (Program5 U V image)
  programContr5 U V propV image = canonicalProgram5 U V propV image ,
    programProp5 U V propV image (canonicalProgram5 U V propV image)
