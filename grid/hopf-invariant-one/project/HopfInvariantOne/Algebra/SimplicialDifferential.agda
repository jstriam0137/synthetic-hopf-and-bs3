{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.SimplicialDifferential where

-- Chain-direction version of the symbolic characteristic-two matrix
-- cancellation. All face indices are the pin's inductive FinData type.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Algebra.CosimplicialDifferential
  using (module Summation; module HomSummation; module HomFamily; module MatrixCancellation)

module Transposition {ℓ} (G : AbGroup ℓ) where
  open AbGroupStr (G .snd)
  open Summation G

  sum-zero : (n : ℕ) → sumFin n (λ _ → 0g) ≡ 0g
  sum-zero zero = refl
  sum-zero (suc n) = cong (0g +_) (sum-zero n) ∙ +IdL 0g

  transpose : (n m : ℕ) (f : F.Fin n → F.Fin m → G .fst)
    → sumFin n (λ i → sumFin m (f i))
      ≡ sumFin m (λ j → sumFin n (λ i → f i j))
  transpose zero m f = sym (sum-zero m)
  transpose (suc n) m f =
    cong (sumFin m (f F.zero) +_) (transpose n m (λ i → f (F.suc i)))
    ∙ sym (sum-additive m (f F.zero) (λ j → sumFin n (λ i → f (F.suc i) j)))

record Faces {ℓ} (A : ℕ → AbGroup ℓ) : Type ℓ where
  field
    face : (n : ℕ) → F.Fin (suc (suc n)) → AbGroupHom (A (suc n)) (A n)
    simplicial : (n : ℕ) (i j : F.Fin (suc (suc n)))
      → F.toℕ i ≤ F.toℕ j → (x : A (suc (suc n)) .fst)
      → face n i .fst (face (suc n) (F.suc j) .fst x)
        ≡ face n j .fst (face (suc n) (F.weakenFin i) .fst x)

module Differential {ℓ} (A : ℕ → AbGroup ℓ) (faces : Faces A)
  (double-zero : (n : ℕ) (x : A n .fst)
    → AbGroupStr._+_ (A n .snd) x x ≡ AbGroupStr.0g (A n .snd)) where
  open Faces faces

  d : (n : ℕ) → AbGroupHom (A (suc n)) (A n)
  d n = HomFamily.sumHom (A (suc n)) (A n) (suc (suc n)) (face n)

  d-squared : (n : ℕ) (x : A (suc (suc n)) .fst)
    → d n .fst (d (suc n) .fst x) ≡ AbGroupStr.0g (A n .snd)
  d-squared n x =
    Summation.sum-cong (A n) (suc (suc n))
      (λ i → face n i .fst (d (suc n) .fst x))
      (λ i → Summation.sumFin (A n) (suc (suc (suc n)))
        (λ j → face n i .fst (face (suc n) j .fst x)))
      (λ i → HomSummation.preserves-sum (face n i)
        (suc (suc (suc n))) (λ j → face (suc n) j .fst x))
    ∙ Transposition.transpose (A n) (suc (suc n)) (suc (suc (suc n)))
        (λ i j → face n i .fst (face (suc n) j .fst x))
    ∙ MatrixCancellation.cancel (A n) (double-zero n) (suc (suc n))
        (λ j i → face n i .fst (face (suc n) j .fst x))
        (λ i j ordered → simplicial n i j ordered x)

module Naturality {ℓA ℓB} (A : ℕ → AbGroup ℓA) (B : ℕ → AbGroup ℓB)
  (facesA : Faces A) (facesB : Faces B)
  (Fmap : (n : ℕ) → AbGroupHom (A n) (B n))
  (commutes : (n : ℕ) (i : F.Fin (suc (suc n))) (x : A (suc n) .fst)
    → Fmap n .fst (Faces.face facesA n i .fst x)
      ≡ Faces.face facesB n i .fst (Fmap (suc n) .fst x)) where

  sum-natural : (n : ℕ) (x : A (suc n) .fst)
    → Fmap n .fst (HomFamily.sumHom (A (suc n)) (A n)
        (suc (suc n)) (Faces.face facesA n) .fst x)
      ≡ HomFamily.sumHom (B (suc n)) (B n)
          (suc (suc n)) (Faces.face facesB n) .fst (Fmap (suc n) .fst x)
  sum-natural n x = HomSummation.preserves-sum (Fmap n) (suc (suc n))
      (λ i → Faces.face facesA n i .fst x)
    ∙ Summation.sum-cong (B n) (suc (suc n))
        (λ i → Fmap n .fst (Faces.face facesA n i .fst x))
        (λ i → Faces.face facesB n i .fst (Fmap (suc n) .fst x))
        (λ i → commutes n i x)

