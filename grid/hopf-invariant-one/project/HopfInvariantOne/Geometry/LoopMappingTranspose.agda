{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopMappingTranspose where

-- Iterated loops of the actual pointed mapping space transpose to maps
-- into iterated loops.  The multiplication computation is at full loop
-- representatives, before any homotopy-group truncation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Homotopy.Loopspace
  using (Ω; Ω^_; Ω→; Ω^→; Ω≃∙; ΩfunExtIso; Ω→pres∙; Ω^→pres∙)

private variable ℓ : Level

one-equivalence : (B D : Pointed ℓ)
  → Ω (B →∙ D ∙) ≃∙ (B →∙ Ω D ∙)
one-equivalence B D = isoToEquiv (ΩfunExtIso B D) , refl

one : (B D : Pointed ℓ) → Ω (B →∙ D ∙) →∙ (B →∙ Ω D ∙)
one B D = ≃∙map (one-equivalence B D)

one-product : (B D : Pointed ℓ) (p q : typ (Ω (B →∙ D ∙)))
  (b : typ B)
  → one B D .fst (p ∙ q) .fst b
    ≡ one B D .fst p .fst b ∙ one B D .fst q .fst b
one-product B D p q b = cong-∙ (λ f → f .fst b) p q

equivalence : (m : ℕ) (B D : Pointed ℓ)
  → (Ω^ m) (B →∙ D ∙) ≃∙ (B →∙ (Ω^ m) D ∙)
equivalence zero B D = idEquiv∙ (B →∙ D ∙)
equivalence (suc m) B D = compEquiv∙ (Ω≃∙ (equivalence m B D))
  (one-equivalence B ((Ω^ m) D))

transpose : (m : ℕ) (B D : Pointed ℓ)
  → (Ω^ m) (B →∙ D ∙) →∙ (B →∙ (Ω^ m) D ∙)
transpose m B D = ≃∙map (equivalence m B D)

transpose-product : (m : ℕ) (B D : Pointed ℓ)
  (p q : typ ((Ω^ (suc m)) (B →∙ D ∙))) (b : typ B)
  → transpose (suc m) B D .fst (p ∙ q) .fst b
    ≡ transpose (suc m) B D .fst p .fst b
      ∙ transpose (suc m) B D .fst q .fst b
transpose-product m B D p q b =
  cong (λ t → one B ((Ω^ m) D) .fst t .fst b)
    (Ω→pres∙ (transpose m B D) p q)
  ∙ one-product B ((Ω^ m) D)
      (Ω→ (transpose m B D) .fst p) (Ω→ (transpose m B D) .fst q) b

module Curried {A B D : Pointed ℓ} (q : A →∙ (B →∙ D ∙)) where

  lifted : (m : ℕ) → (Ω^ m) A →∙ (B →∙ (Ω^ m) D ∙)
  lifted m = transpose m B D ∘∙ Ω^→ m q

  lift-product : (m : ℕ) (x y : typ ((Ω^ (suc m)) A)) (b : typ B)
    → lifted (suc m) .fst (x ∙ y) .fst b
      ≡ lifted (suc m) .fst x .fst b ∙ lifted (suc m) .fst y .fst b
  lift-product m x y b =
    cong (λ t → transpose (suc m) B D .fst t .fst b)
      (Ω^→pres∙ q m x y)
    ∙ transpose-product m B D (Ω^→ (suc m) q .fst x)
        (Ω^→ (suc m) q .fst y) b
