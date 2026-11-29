{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.Realization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base

private
  variable
    ℓ ℓT ℓU : Level
    X : Type ℓ

-- A stage attaches one cone for each cell.  Its boundary type is arbitrary:
-- no set truncation, vertex-only replacement, or proof uniqueness is used.
record Attachment (X : Type ℓ) : Type (ℓ-suc ℓ) where
  field
    Cell : Type ℓ
    Boundary : Cell → Type ℓ
    attach : (c : Cell) → Boundary c → X

module Stage {X : Type ℓ} (D : Attachment X) where
  open Attachment D

  Realization : Type ℓ
  Realization = Pushout (λ (z : Σ Cell Boundary) → attach (fst z) (snd z)) fst

  -- The whole matching homotopy is part of the data, even when Boundary is
  -- disconnected or carries higher homotopy.
  Matching : {T : Type ℓT} → (X → T) → Type (ℓ-max ℓ ℓT)
  Matching {T = T} f =
    Σ[ apex ∈ (Cell → T) ] ((c : Cell) (b : Boundary c) → f (attach c b) ≡ apex c)

  Cocone : (T : Type ℓT) → Type (ℓ-max ℓ ℓT)
  Cocone T = Σ[ previous ∈ (X → T) ] Matching previous

  decode : {T : Type ℓT} → Cocone T → Realization → T
  decode d (inl x) = fst d x
  decode d (inr c) = fst (snd d) c
  decode d (push (c , b) i) = snd (snd d) c b i

  encode : {T : Type ℓT} → (Realization → T) → Cocone T
  encode f = (f ∘ inl) , (f ∘ inr) , (λ c b → cong f (push (c , b)))

  encode-decode : {T : Type ℓT} (d : Cocone T) → encode (decode d) ≡ d
  encode-decode d = refl

  decode-encode : {T : Type ℓT} (f : Realization → T) → decode (encode f) ≡ f
  decode-encode f = funExt λ
    { (inl x) → refl
    ; (inr c) → refl
    ; (push (c , b) i) → refl
    }

  mapping-out-Iso : {T : Type ℓT} → Iso (Realization → T) (Cocone T)
  Iso.fun mapping-out-Iso = encode
  Iso.inv mapping-out-Iso = decode
  Iso.sec mapping-out-Iso = encode-decode
  Iso.ret mapping-out-Iso = decode-encode

  mapping-out : {T : Type ℓT} → (Realization → T) ≃ Cocone T
  mapping-out = isoToEquiv mapping-out-Iso

  postcompose : {T : Type ℓT} {U : Type ℓU} → (T → U) → Cocone T → Cocone U
  postcompose h d =
    (h ∘ fst d) , (h ∘ fst (snd d)) , (λ c b → cong h (snd (snd d) c b))

  encode-natural : {T : Type ℓT} {U : Type ℓU}
    (h : T → U) (f : Realization → T)
    → encode (h ∘ f) ≡ postcompose h (encode f)
  encode-natural h f = refl

  decode-natural : {T : Type ℓT} {U : Type ℓU}
    (h : T → U) (d : Cocone T)
    → decode (postcompose h d) ≡ h ∘ decode d
  decode-natural h d = funExt λ
    { (inl x) → refl
    ; (inr c) → refl
    ; (push (c , b) i) → refl
    }

  restriction : {T : Type ℓT} (d : Cocone T) → decode d ∘ inl ≡ fst d
  restriction d = refl

  apex-computation : {T : Type ℓT} (d : Cocone T)
    → decode d ∘ inr ≡ fst (snd d)
  apex-computation d = refl

  matching-computation : {T : Type ℓT} (d : Cocone T)
    (c : Cell) (b : Boundary c)
    → cong (decode d) (push (c , b)) ≡ snd (snd d) c b
  matching-computation d c b = refl

  constant : {T : Type ℓT} → T → Cocone T
  constant t = (λ _ → t) , (λ _ → t) , (λ _ _ → refl)

  constant-encode : {T : Type ℓT} (t : T) → encode (λ _ → t) ≡ constant t
  constant-encode t = refl

  constant-decode : {T : Type ℓT} (t : T) → decode (constant t) ≡ (λ _ → t)
  constant-decode t = funExt λ
    { (inl x) → refl
    ; (inr c) → refl
    ; (push (c , b) i) → refl
    }
