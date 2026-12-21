{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IndexedSuspension where

-- An equality of suspended maps may use two different arithmetic
-- presentations of the dimensions. Compare the indexed maps one
-- suspension at a time, then recover the equality in a fixed fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)

Hom : ℕ → ℕ → Type₀
Hom m n = S₊∙ (suc m) →∙ S₊∙ (suc n)

record Arrow : Type₀ where
  constructor pack
  field
    domain codomain : ℕ
    map : Hom domain codomain
open Arrow

raise : Arrow → Arrow
raise (pack m n f) = pack (suc m) (suc n) (suspMap m f)

abstract
  same : (m n : ℕ) (f g : Hom m n) → pack m n f ≡ pack m n g → f ≡ g
  same m n f g p = subst2 (λ (u : m ≡ m) (v : n ≡ n) → PathP (λ i → Hom (u i) (v i)) f g)
    (isSetℕ _ _ (cong domain p) refl) (isSetℕ _ _ (cong codomain p) refl)
    (λ i → map (p i))
