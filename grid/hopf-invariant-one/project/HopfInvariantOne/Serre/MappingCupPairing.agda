{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.MappingCupPairing where

-- The actual raw EM cup product as a pointed smash pairing of mapping
-- spaces. Its value on a product vertex is literally pointwise cup.
-- The homogeneous EM target supplies the full pointed zero coherence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Algebra.Ring
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import HopfInvariantOne.Geometry.SmashMapping using (uncurry)
open PlusBis

module Construction {ℓX ℓR : Level} (X : Type ℓX) (R : Ring ℓR) (n m : ℕ) where
  G = Ring→AbGroup R

  Mapping : ℕ → Pointed (ℓ-max ℓX ℓR)
  Mapping k = (X → EM G k) , (λ _ → 0ₖ k)

  target-homogeneous : isHomogeneous (Mapping (n +' m))
  target-homogeneous = isHomogeneousPi (λ _ → isHomogeneousEM (n +' m))

  curried : Mapping n →∙ (Mapping m →∙ Mapping (n +' m) ∙)
  curried .fst f .fst g x = _⌣ₖ_ {G'' = R} {n = n} {m = m} (f x) (g x)
  curried .fst f .snd i x = ⌣ₖ-0ₖ {G'' = R} n m (f x) i
  curried .snd = →∙Homogeneous≡ target-homogeneous
    (funExt λ g → funExt λ x → 0ₖ-⌣ₖ {G'' = R} n m (g x))

  pairing : (Mapping n ⋀∙ Mapping m) →∙ Mapping (n +' m)
  pairing = uncurry curried

  product-vertex : (f : typ (Mapping n)) (g : typ (Mapping m)) (x : X)
    → pairing .fst (inr (f , g)) x ≡ _⌣ₖ_ {G'' = R} {n = n} {m = m} (f x) (g x)
  product-vertex f g x = refl
