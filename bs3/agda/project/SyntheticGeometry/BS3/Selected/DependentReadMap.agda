{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadMap where

-- Mapping the actual dependent reader keeps the literal slice-transport
-- correction.  Both read terms remain the original fromPathP witnesses.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import SyntheticGeometry.BS3.Selected.DependentReadComposition as Read
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposition as Slice

module Construction {ℓA ℓB ℓC : Level} {A : Type ℓA}
  (B : A → Type ℓB) (C : A → Type ℓC) (F : (a : A) → B a → C a) where

  map-total : Σ A B → Σ A C
  map-total s = s .fst , F (s .fst) (s .snd)

  natural : {s t : Σ A B} (h : s ≡ t)
    → Read.read C (cong map-total h)
      ≡ substCommSlice B C F (cong fst h) (s .snd)
        ∙ cong (F (t .fst)) (Read.read B h)
  natural h = Slice.compose (λ _ → Unit) (B ∘ fst) (C ∘ fst)
    (λ s _ → s .snd) (λ s → F (s .fst)) h tt
