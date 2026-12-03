{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.HSpaceCoherence where

-- The manuscript requires two unit homotopies without a coherence field.
-- The library's HSpace requires that their values at the unit agree.
-- Normalize only the right unit homotopy; the pointed type, multiplication,
-- and left unit homotopy stay unchanged.  No associativity is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import HopfInvariantOne.Target

private
  variable
    ℓ : Level

record RawHSpace (X : Pointed ℓ) : Type ℓ where
  field
    μ : X .fst → X .fst → X .fst
    left-unit : (x : X .fst) → μ (pt X) x ≡ x
    right-unit : (x : X .fst) → μ x (pt X) ≡ x

forget-unit-coherence : {X : Pointed ℓ} → HSpace X → RawHSpace X
forget-unit-coherence h = record
  { μ = HSpace.μ h
  ; left-unit = HSpace.μₗ h
  ; right-unit = HSpace.μᵣ h
  }

module Normalize {X : Pointed ℓ} (raw : RawHSpace X) where

  open RawHSpace raw

  -- The left translation by the unit has identity as a two-sided inverse.
  left-translation-iso : Iso (X .fst) (X .fst)
  left-translation-iso = iso (μ (pt X)) (λ x → x) left-unit left-unit

  unit-loop-iso : Iso (pt X ≡ pt X) (μ (pt X) (pt X) ≡ μ (pt X) (pt X))
  unit-loop-iso = congIso left-translation-iso

  correction-loop : pt X ≡ pt X
  correction-loop = Iso.inv unit-loop-iso
    (left-unit (pt X) ∙ sym (right-unit (pt X)))

  correction-compute : cong (μ (pt X)) correction-loop
    ≡ left-unit (pt X) ∙ sym (right-unit (pt X))
  correction-compute = Iso.sec unit-loop-iso
    (left-unit (pt X) ∙ sym (right-unit (pt X)))

  normalized-right-unit : (x : X .fst) → μ x (pt X) ≡ x
  normalized-right-unit x = cong (μ x) correction-loop ∙ right-unit x

  unit-coherence : left-unit (pt X) ≡ normalized-right-unit (pt X)
  unit-coherence = sym
    (cong (_∙ right-unit (pt X)) correction-compute
      ∙ sym (assoc (left-unit (pt X)) (sym (right-unit (pt X))) (right-unit (pt X)))
      ∙ cong (left-unit (pt X) ∙_) (lCancel (right-unit (pt X)))
      ∙ sym (rUnit (left-unit (pt X))))

  coherent : HSpace X
  coherent = record
    { μ = μ
    ; μₗ = left-unit
    ; μᵣ = normalized-right-unit
    ; μₗᵣ = unit-coherence
    }

coherify : {X : Pointed ℓ} → RawHSpace X → HSpace X
coherify raw = Normalize.coherent raw

coherify-preserves-multiplication : {X : Pointed ℓ} (raw : RawHSpace X)
  → HSpace.μ (coherify raw) ≡ RawHSpace.μ raw
coherify-preserves-multiplication raw = refl

coherify-preserves-left-unit : {X : Pointed ℓ} (raw : RawHSpace X)
  → HSpace.μₗ (coherify raw) ≡ RawHSpace.left-unit raw
coherify-preserves-left-unit raw = refl

-- The manuscript's uncurried Sigma expression, related to the record by
-- explicit inverse functions.  Neither presentation has a coherence field.
ManuscriptHSpace : (X : Pointed ℓ) → Type ℓ
ManuscriptHSpace X = Σ[ m ∈ (X .fst × X .fst → X .fst) ]
  (((x : X .fst) → m (pt X , x) ≡ x)
    × ((x : X .fst) → m (x , pt X) ≡ x))

manuscript-to-raw : {X : Pointed ℓ} → ManuscriptHSpace X → RawHSpace X
manuscript-to-raw (m , l , r) = record
  { μ = λ x y → m (x , y)
  ; left-unit = l
  ; right-unit = r
  }

raw-to-manuscript : {X : Pointed ℓ} → RawHSpace X → ManuscriptHSpace X
raw-to-manuscript raw = (λ xy → RawHSpace.μ raw (xy .fst) (xy .snd)) ,
  RawHSpace.left-unit raw , RawHSpace.right-unit raw

manuscript-raw-iso : (X : Pointed ℓ) → Iso (ManuscriptHSpace X) (RawHSpace X)
manuscript-raw-iso X = iso manuscript-to-raw raw-to-manuscript
  (λ _ → refl) (λ _ → refl)

RawHopfInvariantOneStatement : Type
RawHopfInvariantOneStatement = (n : ℕ) → RawHSpace (S₊∙ n) → AllowedDimension n

ManuscriptHopfInvariantOneStatement : Type
ManuscriptHopfInvariantOneStatement =
  (n : ℕ) → ManuscriptHSpace (S₊∙ n) → AllowedDimension n

library-theorem-covers-raw : HopfInvariantOneStatement → RawHopfInvariantOneStatement
library-theorem-covers-raw theorem n raw = theorem n (coherify raw)

raw-theorem-covers-library : RawHopfInvariantOneStatement → HopfInvariantOneStatement
raw-theorem-covers-library theorem n h = theorem n (forget-unit-coherence h)

library-theorem-covers-manuscript : HopfInvariantOneStatement
  → ManuscriptHopfInvariantOneStatement
library-theorem-covers-manuscript theorem n raw =
  theorem n (coherify (manuscript-to-raw raw))

-- Classification statements are propositions, so the two implications
-- yield an equivalence of theorem types.  No equivalence between the raw
-- and coherent H-space STRUCTURE types is asserted.
raw-target-equivalent : RawHopfInvariantOneStatement ≃ HopfInvariantOneStatement
raw-target-equivalent = isoToEquiv (iso raw-theorem-covers-library library-theorem-covers-raw
  (λ _ → isPropΠ (λ n → isPropΠ (λ _ → isPropAllowedDimension n)) _ _)
  (λ _ → isPropΠ (λ n → isPropΠ (λ _ → isPropAllowedDimension n)) _ _))
