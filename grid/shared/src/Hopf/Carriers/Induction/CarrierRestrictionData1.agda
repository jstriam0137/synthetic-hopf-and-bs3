{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionData1 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  Region = C → Type ℓ
  Ambient = D → Type ℓ
  Certificate : Region → C → Type ℓ
  Certificate U p = (q : C) → le q p → U q
  Below : C → Region
  Below p q = pr q p
  Include : Region → Region → Type ℓ
  Include U V = (p : C) → U p → V p
  Inc : Ambient → Ambient → Type ℓ
  Inc V W = (d : D) → V d → W d
  Image : Region → Ambient → Type ℓ
  Image U V = (p : C) → U p → Inc (T p) V
  includeFaces : {U : Region} {p : C} → Certificate U p → Include (Below p) U
  includeFaces u q h = u q (weak h)
  mapCertificate : {U V : Region} → Include U V → {p : C} → Certificate U p → Certificate V p
  mapCertificate j u q h = j q (u q h)
  restrictImage : {U V : Region} {W : Ambient} → Include U V → Image V W → Image U W
  restrictImage j image p u = image p (j p u)
  composeImage : {U : Region} {V W : Ambient} → Inc V W → Image U V → Image U W
  composeImage k image p u d t = k d (image p u d t)
  directImage : {U : Region} {V : Ambient} → Image U V → {p : C} → Certificate U p → Image (Below p) V
  directImage image u q h = image q (u q (weak h))
  cellInclusion : {U : Region} {V : Ambient} → Image U V → {p : C} → Certificate U p → Inc (T p) V
  cellInclusion image {p} u = image p (u p (ident p))
  insideImage : (p : C) → Image (Below p) (T p)
  insideImage p q h = inside q p h
  imageProp : (U : Region) (V : Ambient) → ((d : D) → isProp (V d)) → isProp (Image U V)
  imageProp U V propV = isPropΠ λ p → isPropΠ λ u → isPropΠ λ d → isPropΠ λ t → propV d

  Program1 : (U : Region) (V : Ambient) → Image U V → Type ℓ
  Program1 U V image = Unit*
  TotalProgram1 : Region → Ambient → Type ℓ
  TotalProgram1 U V = Σ (Image U V) (Program1 U V)
  programProp1 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    (image : Image U V) → isProp (Program1 U V image)
  programProp1 U V propV image = isPropUnit*
  totalProp1 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d)) → isProp (TotalProgram1 U V)
  totalProp1 U V propV = isPropΣ (imageProp U V propV) (programProp1 U V propV)
  abstract
    canonicalProgram1 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
      (image : Image U V) → Program1 U V image
    canonicalProgram1 U V propV image = tt*
  canonicalTotal1 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → TotalProgram1 U V
  canonicalTotal1 U V propV image = image , canonicalProgram1 U V propV image
  restrictProgram1 : {U V : Region} {W : Ambient} (j : Include U V) (image : Image V W)
    → Program1 V W image → Program1 U W (restrictImage j image)
  restrictProgram1 j image program = tt*
  restrictTotal1 : {U V : Region} {W : Ambient} → Include U V → TotalProgram1 V W → TotalProgram1 U W
  restrictTotal1 j pair = restrictImage j (fst pair) , restrictProgram1 j (fst pair) (snd pair)
  mapProgram1 : {U : Region} {V W : Ambient} (k : Inc V W) (image : Image U V)
    → Program1 U V image → Program1 U W (composeImage k image)
  mapProgram1 k image program = tt*
  mapTotal1 : {U : Region} {V W : Ambient} → Inc V W → TotalProgram1 U V → TotalProgram1 U W
  mapTotal1 k pair = composeImage k (fst pair) , mapProgram1 k (fst pair) (snd pair)
