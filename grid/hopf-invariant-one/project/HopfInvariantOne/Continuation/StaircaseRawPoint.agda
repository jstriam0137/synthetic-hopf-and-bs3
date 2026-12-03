{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.StaircaseRawPoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inl)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private module L = Layers.At F G f g using (module L)
  private module S = Slot.At F G f g using (CF; CG; wedge; raw; cell; layer)
  back : (n i j : ℕ) → typ (L.L.L.WedgeLayers n i j) → typ (S.layer n i j)
  back n i j = ≃∙map (invEquiv∙ (L.L.L.equivalence n i j)) .fst
  abstract
    unfolds : (p r i j : ℕ) (l : typ (S.CF (Slot.advance p i) ⋀∙ S.CG (r + j))) →
      S.raw p r i j .fst l ≡ back (p + r) i j (S.wedge p r i j .fst l)
    unfolds p r i j l = refl
    head : (n i j : ℕ) (l : typ (S.CF i ⋀∙ S.CG (suc (n + j)))) →
      S.wedge 0 (suc n) i j .fst l ≡ inl (S.cell i (suc (n + j)) .fst l)
    head n i j l = refl
