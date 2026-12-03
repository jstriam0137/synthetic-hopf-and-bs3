{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.CosimplicialDifferential where

-- In characteristic two, the sum of all cofaces squares to zero in
-- every arity. The finite cancellation is proved symbolically, not by
-- expanding the individual arities of a particular polynomial model.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; suc-≤-suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

module Summation {ℓ} (G : AbGroup ℓ) where
  open AbGroupStr (G .snd)

  sumFin : (n : ℕ) → (F.Fin n → G .fst) → G .fst
  sumFin zero f = 0g
  sumFin (suc n) f = f F.zero + sumFin n (λ i → f (F.suc i))

  sum-cong : (n : ℕ) (f g : F.Fin n → G .fst)
    → ((i : F.Fin n) → f i ≡ g i) → sumFin n f ≡ sumFin n g
  sum-cong zero f g pointwise = refl
  sum-cong (suc n) f g pointwise = cong₂ _+_ (pointwise F.zero)
    (sum-cong n (λ i → f (F.suc i)) (λ i → g (F.suc i))
      (λ i → pointwise (F.suc i)))

  private
    interchange : (a b c d : G .fst)
      → (a + b) + (c + d) ≡ (a + c) + (b + d)
    interchange a b c d = sym (+Assoc a b (c + d))
      ∙ cong (a +_) (+Assoc b c d)
      ∙ cong (λ z → a + (z + d)) (+Comm b c)
      ∙ cong (a +_) (sym (+Assoc c b d))
      ∙ +Assoc a c (b + d)

  sum-additive : (n : ℕ) (f g : F.Fin n → G .fst)
    → sumFin n (λ i → f i + g i) ≡ sumFin n f + sumFin n g
  sum-additive zero f g = sym (+IdR 0g)
  sum-additive (suc n) f g =
    cong ((f F.zero + g F.zero) +_)
      (sum-additive n (λ i → f (F.suc i)) (λ i → g (F.suc i)))
    ∙ interchange (f F.zero) (g F.zero)
        (sumFin n (λ i → f (F.suc i))) (sumFin n (λ i → g (F.suc i)))

module HomSummation {ℓ ℓ′} {G : AbGroup ℓ} {H : AbGroup ℓ′}
  (f : AbGroupHom G H) where
  private
    module Source = Summation G
    module Target = Summation H
    module Hs = AbGroupStr (H .snd)
    module fh = IsGroupHom (f .snd)

  preserves-sum : (n : ℕ) (g : F.Fin n → G .fst)
    → f .fst (Source.sumFin n g) ≡ Target.sumFin n (λ i → f .fst (g i))
  preserves-sum zero g = fh.pres1
  preserves-sum (suc n) g = fh.pres· (g F.zero) (Source.sumFin n (λ i → g (F.suc i)))
    ∙ cong (Hs._+_ (f .fst (g F.zero))) (preserves-sum n (λ i → g (F.suc i)))

module HomFamily {ℓ ℓ′} (G : AbGroup ℓ) (H : AbGroup ℓ′) where
  private
    module Target = Summation H
    module Gs = AbGroupStr (G .snd)
    module Hs = AbGroupStr (H .snd)

  sumHom : (n : ℕ) → (F.Fin n → AbGroupHom G H) → AbGroupHom G H
  sumHom n fs .fst x = Target.sumFin n (λ i → fs i .fst x)
  sumHom n fs .snd = makeIsGroupHom λ x y →
    Target.sum-cong n (λ i → fs i .fst (Gs._+_ x y))
      (λ i → Hs._+_ (fs i .fst x) (fs i .fst y))
      (λ i → IsGroupHom.pres· (fs i .snd) x y)
    ∙ Target.sum-additive n (λ i → fs i .fst x) (λ i → fs i .fst y)

module MatrixCancellation {ℓ} (G : AbGroup ℓ)
  (double-zero : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  open AbGroupStr (G .snd)
  open Summation G

  -- The (n+1)-by-n matrix is paired across its missing diagonal.
  -- Removing its first row and first column gives the smaller matrix.
  cancel : (n : ℕ) (f : F.Fin (suc n) → F.Fin n → G .fst)
    → ((i j : F.Fin n) → F.toℕ i ≤ F.toℕ j
      → f (F.suc j) i ≡ f (F.weakenFin i) j)
    → sumFin (suc n) (λ j → sumFin n (f j)) ≡ 0g
  cancel zero f relation = +IdR 0g
  cancel (suc n) f relation =
    cong (row +_) (sum-additive (suc n)
      (λ j → f (F.suc j) F.zero)
      (λ j → sumFin n (λ i → f (F.suc j) (F.suc i))))
    ∙ cong (λ z → row + (z + remainder))
        (sum-cong (suc n) (λ j → f (F.suc j) F.zero) (f F.zero)
          (λ j → relation F.zero j zero-≤))
    ∙ +Assoc row row remainder
    ∙ cong (_+ remainder) (double-zero row)
    ∙ +IdL remainder
    ∙ cancel n shifted
        (λ i j ordered → relation (F.suc i) (F.suc j) (suc-≤-suc ordered))
    where
    row = sumFin (suc n) (f F.zero)
    shifted : F.Fin (suc n) → F.Fin n → G .fst
    shifted j i = f (F.suc j) (F.suc i)
    remainder = sumFin (suc n) (λ j → sumFin n (shifted j))

record Cofaces {ℓ} (A : ℕ → AbGroup ℓ) : Type ℓ where
  field
    face : (n : ℕ) → F.Fin (suc (suc n)) → AbGroupHom (A n) (A (suc n))
    cosimplicial : (n : ℕ) (i j : F.Fin (suc (suc n)))
      → F.toℕ i ≤ F.toℕ j → (x : A n .fst)
      → face (suc n) (F.suc j) .fst (face n i .fst x)
        ≡ face (suc n) (F.weakenFin i) .fst (face n j .fst x)

module Differential {ℓ} (A : ℕ → AbGroup ℓ) (cofaces : Cofaces A)
  (double-zero : (n : ℕ) (x : A n .fst)
    → AbGroupStr._+_ (A n .snd) x x ≡ AbGroupStr.0g (A n .snd)) where
  open Cofaces cofaces

  d : (n : ℕ) → AbGroupHom (A n) (A (suc n))
  d n = HomFamily.sumHom (A n) (A (suc n)) (suc (suc n)) (face n)

  d-squared : (n : ℕ) (x : A n .fst)
    → d (suc n) .fst (d n .fst x) ≡ AbGroupStr.0g (A (suc (suc n)) .snd)
  d-squared n x =
    Summation.sum-cong (A (suc (suc n))) (suc (suc (suc n)))
      (λ j → face (suc n) j .fst (d n .fst x))
      (λ j → Summation.sumFin (A (suc (suc n))) (suc (suc n))
        (λ i → face (suc n) j .fst (face n i .fst x)))
      (λ j → HomSummation.preserves-sum (face (suc n) j)
        (suc (suc n)) (λ i → face n i .fst x))
    ∙ MatrixCancellation.cancel (A (suc (suc n))) (double-zero (suc (suc n)))
        (suc (suc n)) (λ j i → face (suc n) j .fst (face n i .fst x))
        (λ i j ordered → cosimplicial n i j ordered x)
