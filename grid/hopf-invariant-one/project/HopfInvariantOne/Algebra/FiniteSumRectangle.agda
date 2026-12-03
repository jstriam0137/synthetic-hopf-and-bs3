{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteSumRectangle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
import Cubical.Data.Empty
open import Cubical.Relation.Nullary
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinData.Properties using (discreteFin)
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin; sumFin-single; sumFin-zero; sumFin-cong; sumFin-additive)

swap-sums : ∀ k l (a : F.Fin k → F.Fin l → ℕ) →
  sumFin k (λ i → sumFin l (a i)) ≡ sumFin l (λ j → sumFin k (λ i → a i j))
swap-sums zero l a = sym (sumFin-zero l _ (λ _ → refl))
swap-sums (suc k) l a = cong (sumFin l (a F.zero) +_) (swap-sums k l (λ i j → a (F.suc i) j))
  ∙ sym (sumFin-additive l (a F.zero) (λ j → sumFin k (λ i → a (F.suc i) j)))

module Rectangle {k l m : ℕ} (e : (F.Fin k × F.Fin l) ≃ F.Fin m) (f : F.Fin m → ℕ) where
  private
    value : ∀ (h x : F.Fin m) → Dec (h ≡ x) → ℕ
    value h x (yes _) = f h
    value h x (no _) = 0
    mark : F.Fin m → F.Fin m → ℕ
    mark h x = value h x (discreteFin h x)
    match : ∀ h x → h ≡ x → mark h x ≡ f h
    match h x p with discreteFin h x
    ... | yes _ = refl
    ... | no ne = Cubical.Data.Empty.rec (ne p)
    miss : ∀ h x → ¬ (h ≡ x) → mark h x ≡ 0
    miss h x ne with discreteFin h x
    ... | yes p = Cubical.Data.Empty.rec (ne p)
    ... | no _ = refl
    all : ∀ h → sumFin m (mark h) ≡ f h
    all h = sumFin-single m h _ _ (match h h refl) (λ x ne → miss h x (λ p → ne (sym p)))
    at : ∀ x → sumFin k (λ i → sumFin l (λ j → mark (e .fst (i , j)) x)) ≡ f x
    at x = sumFin-single k i (f x) _ row others
      where
      i = invEq e x .fst
      j = invEq e x .snd
      same : ∀ h v → e .fst (h , v) ≡ x → (h , v) ≡ invEq e x
      same h v p = sym (retEq e (h , v)) ∙ cong (invEq e) p
      row = sumFin-single l j _ _
        (match (e .fst (i , j)) x (secEq e x) ∙ cong f (secEq e x))
        (λ v ne → miss (e .fst (i , v)) x (λ p → ne (cong snd (same i v p))))
      others : ∀ h → ¬ (h ≡ i) → sumFin l (λ v → mark (e .fst (h , v)) x) ≡ 0
      others h ne = sumFin-zero l _ λ v → miss (e .fst (h , v)) x (λ p → ne (cong fst (same h v p)))
  flatten : sumFin k (λ i → sumFin l (λ j → f (e .fst (i , j)))) ≡ sumFin m f
  flatten = sumFin-cong k _ _ (λ i → sumFin-cong l _ _ (λ j → sym (all (e .fst (i , j))))
             ∙ swap-sums l m (λ j x → mark (e .fst (i , j)) x))
    ∙ swap-sums k m (λ i x → sumFin l (λ j → mark (e .fst (i , j)) x))
    ∙ sumFin-cong m _ _ at
