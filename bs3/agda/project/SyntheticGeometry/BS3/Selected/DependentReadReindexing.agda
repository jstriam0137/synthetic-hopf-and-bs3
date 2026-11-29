{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadReindexing where

-- Exact variation and base reindexing of the original fromPathP reader.
-- The full congruence-of-composition filler is retained when fixed frame
-- components are embedded into a larger dependent total space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (lUnit; congFunct)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadComposition as Read

module Variation {ℓA ℓB : Level} {A : Type ℓA} (B : A → Type ℓB)
  {s t : Σ A B} (h₀ : s ≡ t) where

  adjust : s .fst ≡ t .fst → B (t .fst)
  adjust p = subst B p (s .snd)

  change : {h₁ : s ≡ t} (H : h₀ ≡ h₁)
    → Read.read B h₀
      ≡ cong adjust (cong (cong fst) H) ∙ Read.read B h₁
  change H = J
    (λ h₁ H → Read.read B h₀
      ≡ cong adjust (cong (cong fst) H) ∙ Read.read B h₁)
    (lUnit (Read.read B h₀)) H

module Reindex {ℓA ℓD ℓC : Level} {A : Type ℓA} {D : Type ℓD}
  (e : A → D) (C : D → Type ℓC) where

  embed : Σ A (C ∘ e) → Σ D C
  embed s = e (s .fst) , s .snd

  read : {s t : Σ A (C ∘ e)} (h : s ≡ t)
    → Read.read C (cong embed h) ≡ Read.read (C ∘ e) h
  read h = refl

  module Composition {s t u : Σ A (C ∘ e)} (h : s ≡ t) (q : t ≡ u) where
    mapped : embed s ≡ embed u
    mapped = cong embed (h ∙ q)
    pasted : embed s ≡ embed u
    pasted = cong embed h ∙ cong embed q
    complete : mapped ≡ pasted
    complete = congFunct embed h q

    projection : cong fst mapped ≡ cong fst pasted
    projection = cong (cong fst) complete

    adjust : e (s .fst) ≡ e (u .fst) → C (e (u .fst))
    adjust p = subst C p (s .snd)

    read-composition : Read.read (C ∘ e) (h ∙ q)
      ≡ cong adjust projection ∙ Read.read C pasted
    read-composition = Variation.change C mapped complete
