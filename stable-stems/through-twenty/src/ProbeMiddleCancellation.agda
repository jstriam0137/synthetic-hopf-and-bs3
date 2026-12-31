{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeMiddleCancellation where

-- Every point of the relative stage is a rotation through the three
-- middle loops once its bottom two tracks are fixed. The higher tracks
-- are retained and impose no choices in these three coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; assoc)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop-zero; cup-loop-equivalence)
open import TwentyRelativeDomain using (K)
open import ProbeRotationColumns using (L; M; d; entry)

module Along (f : (n : ℕ) → typ (K n) ≃ (pt (K (suc n)) ≡ pt (K (suc n))))
  (e : (n : ℕ) → fst (f n) (pt (K n)) ≡ refl) where
  abstract
    loop : (n : ℕ) {y : typ (K (suc n))} (p q : y ≡ pt (K (suc n))) → typ (K n)
    loop n p q = invEq (f n) (sym (sym p ∙ q))

    read : (n : ℕ) {y : typ (K (suc n))} (p q : y ≡ pt (K (suc n))) →
      p ∙ sym (fst (f n) (loop n p q)) ≡ q
    read n p q = cong (λ z → p ∙ sym z) (secEq (f n) (sym (sym p ∙ q)))
      ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

    skip : (n : ℕ) {y : typ (K (suc n))} (p : y ≡ pt (K (suc n))) →
      p ∙ sym (fst (f n) (pt (K n))) ≡ p
    skip n p = cong (λ z → p ∙ sym z) (e n) ∙ sym (rUnit p)

  λ₀ : (m : typ M) → pt L ≡ pt L
  λ₀ m j i = fst (f (d (fst i))) (fst (entry (fst i)) m) j

module At′ (f : (n : ℕ) → typ (K n) ≃ (pt (K (suc n)) ≡ pt (K (suc n))))
  (e : (n : ℕ) → fst (f n) (pt (K n)) ≡ refl) (y : typ L) (p q : y ≡ pt L) where
  open Along f e
  track : (i : Fin 10) → Type
  track i = Path (y i ≡ pt L i) (λ j → p j i) (λ j → q j i)

  tail : (i : Fin 5) → Fin 10
  tail (i , t) = 5 + i , t

  private
    u : (i : Fin 10) → y i ≡ pt L i
    u i j = p j i
    v : (i : Fin 10) → y i ≡ pt L i
    v i j = q j i

  m : typ M
  m = loop 52 (u (2 , tt)) (v (2 , tt)) , loop 53 (u (3 , tt)) (v (3 , tt)) ,
      loop 54 (u (4 , tt)) (v (4 , tt))

  abstract
    cancel : track (0 , tt) → track (1 , tt) → ((i : Fin 5) → track (tail i)) →
      p ∙ sym (λ₀ m) ≡ q
    cancel a b c t j i = each i t j
      where
      each : (i : Fin 10) → Path (y i ≡ pt L i)
          (λ j → (p ∙ sym (λ₀ m)) j i) (v i)
      each (0 , tt) = skip (d 0) (u (0 , tt)) ∙ a
      each (1 , tt) = skip (d 1) (u (1 , tt)) ∙ b
      each (2 , tt) = read 52 (u (2 , tt)) (v (2 , tt))
      each (3 , tt) = read 53 (u (3 , tt)) (v (3 , tt))
      each (4 , tt) = read 54 (u (4 , tt)) (v (4 , tt))
      each (suc (suc (suc (suc (suc i)))) , t) = skip (d (5 + i)) (u (5 + i , t)) ∙ c (i , t)

module At = At′ cup-loop-equivalence cup-loop-zero
