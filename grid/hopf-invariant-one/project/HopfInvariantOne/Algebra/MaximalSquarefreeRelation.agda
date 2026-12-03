{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MaximalSquarefreeRelation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; <-weaken; splitℕ-≤)
open import Cubical.Data.Bool using (Bool; true; false; _and_; dichotomyBool; false≢true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
import HopfInvariantOne.Algebra.FiniteBlockParity as Fold

module At {A : Type₀} (order : isFinOrd A) (length : A → ℕ) where
  module S = Fold.At order using (parity; single)
  private
    e : F.Fin (order .fst) ≃ A
    e = compEquiv FinData≃SumFin (invEquiv (order .snd))
  module Support (c : A → Bool) where
    private
      Best : ∀ n → (F.Fin n → A) → A → Type₀
      Best n list seed = Σ[ top ∈ A ] (c top ≡ true) × (length seed ≤ length top)
        × ((j : F.Fin n) → c (list j) ≡ true → length (list j) ≤ length top)
      scan : ∀ n list seed → c seed ≡ true → Best n list seed
      scan zero list seed live = seed , live , ≤-refl , λ ()
      scan (suc n) list seed live with scan n (λ i → list (F.suc i)) seed live | dichotomyBool (c (list F.zero))
      ... | (top , yes , grows , bounds) | inr off = top , yes , grows , λ
        { F.zero h → E.rec (false≢true (sym off ∙ h)) ; (F.suc i) h → bounds i h }
      ... | (top , yes , grows , bounds) | inl on with splitℕ-≤ (length (list F.zero)) (length top)
      ...   | inl small = top , yes , grows , λ { F.zero h → small ; (F.suc i) h → bounds i h }
      ...   | inr big = list F.zero , on , ≤-trans grows (<-weaken big) , λ
        { F.zero h → ≤-refl ; (F.suc i) h → ≤-trans (bounds i h) (<-weaken big) }
    maximum : (seed : A) → c seed ≡ true → Σ[ top ∈ A ] (c top ≡ true)
      × ((a : A) → c a ≡ true → length a ≤ length top)
    maximum seed alive = top , win .snd .fst , λ a h → subst (λ z → length z ≤ length top) (secEq e a)
      (win .snd .snd .snd (invEq e a) (cong c (secEq e a) ∙ h))
      where
      win = scan (order .fst) (e .fst) seed alive
      top = win .fst
  module Matrix (entry : A → A → Bool) (one : ∀ i → entry i i ≡ true)
    (zero-off : ∀ i j → length j ≤ length i → (j ≡ i → E.⊥) → entry i j ≡ false) where
    row : (A → Bool) → A → Bool
    row c i = S.parity (λ j → c j and entry i j)
    detects : (c : A → Bool) (seed : A) → c seed ≡ true → Σ[ top ∈ A ] row c top ≡ true
    detects c seed active = top , S.single top (λ a → c a and entry top a) vanishes ∙ cong₂ _and_ on (one top)
      where
      best = Support.maximum c seed active
      top = best .fst
      on = best .snd .fst
      vanishes : ∀ j → (j ≡ top → E.⊥) → c j and entry top j ≡ false
      vanishes j ne with dichotomyBool (c j)
      ... | inr off = cong (_and entry top j) off
      ... | inl yes = cong₂ _and_ yes (zero-off top j (best .snd .snd j yes) ne)
    kernel : (c : A → Bool) → (∀ top → row c top ≡ false) → ∀ i → c i ≡ false
    kernel c killed i with dichotomyBool (c i)
    ... | inr off = off
    ... | inl yes = E.rec (false≢true (sym (killed (p .fst)) ∙ p .snd))
      where p = detects c i yes
