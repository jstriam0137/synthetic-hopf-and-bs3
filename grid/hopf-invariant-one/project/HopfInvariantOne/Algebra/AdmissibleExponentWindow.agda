{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissibleExponentWindow where

-- Any explicitly enumerated injective list covering all polynomial
-- generators in a window gives the actual exponent-vector basis
-- *throughout* that window. Higher-cost extra entries are allowed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Relation.Nullary
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.AdmissibleBinaryMonomials as Binary
import HopfInvariantOne.Algebra.AdmissibleWords as W
open import HopfInvariantOne.Algebra.AdmissiblePolynomialWindow using (discrete-strict)
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin; sumFin-single; sumFin-zero; sumFin-cong)

module At (n D : ℕ) (positive : 0 < n) (k : ℕ) (v : F.Fin k → W.Strict n)
  (distinct : ∀ i j → v i ≡ v j → i ≡ j)
  (cover : ∀ x → n + W.degree (x .fst) ≤ D → Σ[ i ∈ F.Fin k ] v i ≡ x) where
  private module B = Binary.At n D positive using (module M; module E; deg; product; extent; power-degree; too-large)
  module M = B.M
  cost : W.Strict n → ℕ
  cost x = n + W.degree (x .fst)
  encode : (F.Fin k → ℕ) → M.Monomial
  encode a = B.product k (λ i → M.power FCM.⟦ v i ⟧ (a i))
  read : M.Monomial → F.Fin k → ℕ
  read m i = M.multiplicity (v i) m
  degree = B.deg
  weight : (F.Fin k → ℕ) → ℕ
  weight a = sumFin k (λ i → a i · cost (v i))
  size-formula : ∀ a → degree (encode a) ≡ weight a
  size-formula a = B.extent degree refl (λ _ _ → refl) k _
    ∙ sumFin-cong k _ _ (λ i → B.power-degree (v i) (a i))
  on-count : ∀ a i → read (encode a) i ≡ a i
  on-count a i = B.extent (M.multiplicity (v i)) refl (λ _ _ → refl) k _
    ∙ sumFin-single k i _ _ (M.generator-power-self (v i) (a i))
      (λ j ne → M.generator-power-other (v i) (v j) (λ e → ne (sym (distinct i j e))) (a j))
  recover : ∀ m → degree m ≤ D → encode (read m) ≡ m
  recover m bounded = B.E.multiplicity-extensional _ _ λ x → cases x (splitℕ-< D (cost x))
    where
    cases : ∀ x → (D < cost x) ⊎ (cost x ≤ D) → M.multiplicity x (encode (read m)) ≡ M.multiplicity x m
    cases x (inr low) = subst (λ y → M.multiplicity y (encode (read m)) ≡ M.multiplicity y m)
      (cover x low .snd) (on-count (read m) (cover x low .fst))
    cases x (inl high) = B.extent (M.multiplicity x) refl (λ _ _ → refl) k _
      ∙ sumFin-zero k _ (λ i → vanish i (discrete-strict n x (v i))) ∙ sym gone
      where
      gone = B.too-large x m (≤<-trans bounded high)
      vanish : ∀ i → Dec (x ≡ v i) → M.multiplicity x (M.power FCM.⟦ v i ⟧ (read m i)) ≡ 0
      vanish i (no ne) = M.generator-power-other x (v i) ne (read m i)
      vanish i (yes e) = cong (λ y → M.multiplicity y (M.power FCM.⟦ v i ⟧ (read m i))) e
        ∙ M.generator-power-self (v i) (read m i) ∙ cong (λ y → M.multiplicity y m) (sym e) ∙ gone
  module In (p : ℕ) (bound : p ≤ D) where
    Vectors = Σ[ a ∈ (F.Fin k → ℕ) ] weight a ≡ p
    Mons = Σ[ m ∈ M.Monomial ] degree m ≡ p
    forward : Vectors → Mons
    forward (a , e) = encode a , size-formula a ∙ e
    reverse : Mons → Vectors
    reverse (m , e) = read m , sym (size-formula (read m)) ∙ cong degree (recover m (subst (_≤ D) (sym e) bound)) ∙ e
    equivalence : Vectors ≃ Mons
    equivalence = isoToEquiv (iso forward reverse
      (λ m → Σ≡Prop (λ _ → isSetℕ _ _) (recover (m .fst) (subst (_≤ D) (sym (m .snd)) bound)))
      (λ a → Σ≡Prop (λ _ → isSetℕ _ _) (funExt (on-count (a .fst)))))
