{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SubstCommSliceComposition where

-- Composition coherence for the literal transport-fillerExt definition
-- of substCommSlice.  The reflexive case varies the constant transport
-- faces; the general case uses ordinary dependent path induction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Function using (_∘_)

private
  module Reflexive {ℓB ℓC ℓD : Level}
    {B : Type ℓB} {C : Type ℓC} {D : Type ℓD}
    (F : B → C) (G : C → D) (u : B) where

    hold : ∀ {ℓ} (X : Type ℓ) → I → X → X
    hold X r x = transp (λ _ → X) r x

    direct : (r : I) → hold D r (G (F u)) ≡ G (F (hold B r u))
    direct r i = hold D (i ∨ r) (G (F (hold B (~ i ∨ r) u)))

    first : (r : I) → hold D r (G (F u)) ≡ G (hold C r (F u))
    first r i = hold D (i ∨ r) (G (hold C (~ i ∨ r) (F u)))

    second : (r : I) → G (hold C r (F u)) ≡ G (F (hold B r u))
    second r i = G (hold C (i ∨ r) (F (hold B (~ i ∨ r) u)))

    Coherence : I → Type ℓD
    Coherence r = direct r ≡ first r ∙ second r

    comparison : Coherence i0
    comparison = transport (λ i → Coherence (~ i)) (rUnit refl)

compose : ∀ {ℓA ℓB ℓC ℓD} {A : Type ℓA}
  (B : A → Type ℓB) (C : A → Type ℓC) (D : A → Type ℓD)
  (F : (a : A) → B a → C a) (G : (a : A) → C a → D a)
  {x y : A} (p : x ≡ y) (u : B x)
  → substCommSlice B D (λ a → G a ∘ F a) p u
    ≡ substCommSlice C D G p (F x u)
      ∙ cong (G y) (substCommSlice B C F p u)
compose B C D F G {x = x} p u = J
  (λ y p → (u : B x)
    → substCommSlice B D (λ a → G a ∘ F a) p u
      ≡ substCommSlice C D G p (F x u)
        ∙ cong (G y) (substCommSlice B C F p u))
  (λ u → Reflexive.comparison (F x) (G x) u) p u
