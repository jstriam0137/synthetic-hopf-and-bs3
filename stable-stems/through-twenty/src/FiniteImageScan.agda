{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteImageScan where

-- For a short list in a type with decidable equality on that list,
-- give either labels or an explicit sublist with distinct entries.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; ·-suc; +-suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin.Base using (Fin; fsuc; any?)
open import Cubical.Data.Fin.Properties using (discreteFin; fsuc-inj; pigeonhole; Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.Data.Empty as Empty
open import StemThree.FiniteFamilyBound using (Labels)

private
  neg : {A : Type₀} → Dec A → Dec (¬ A)
  neg (yes p) = no (λ q → q p)
  neg (no f) = yes f

module Scan {l : ℕ} {X : Type₀} (f : Fin l → X)
    (test-at : (i j : Fin l) → Dec (f i ≡ f j)) where
    List : ℕ → Type₀
    List n = Σ[ v ∈ (Fin n → Fin l) ] ((i j : Fin n) → f (v i) ≡ f (v j) → i ≡ j)

    module More (n : ℕ) (u : List n) where
      v = fst u
      Seen : Fin l → Type₀
      Seen x = Σ[ i ∈ Fin n ] f (v i) ≡ f x
      test : (x : Fin l) → Dec (Seen x)
      test x = any? {n = n} (λ i → test-at (v i) x)
      force : (x : Fin l) → ¬ (¬ Seen x) → Seen x
      force x p with test x
      ... | yes t = t
      ... | no t = Empty.rec (p t)

      add : (x : Fin l) → ¬ Seen x → List (suc n)
      add x t = w , unique
        where
        w : Fin (suc n) → Fin l
        w (zero , tt) = x
        w (suc i , p) = v (i , p)
        unique : (i j : Fin (suc n)) → f (w i) ≡ f (w j) → i ≡ j
        unique (zero , tt) (zero , tt) _ = refl
        unique (zero , tt) (suc j , q) p = Empty.rec (t ((j , q) , sym p))
        unique (suc i , q) (zero , tt) p = Empty.rec (t ((i , q) , p))
        unique (suc i , p) (suc j , q) e = cong fsuc (snd u (i , p) (j , q) e)

      next : Labels n f ⊎ List (suc n)
      next with any? {n = l} {P = λ x → ¬ Seen x} (λ x → neg (test x))
      ... | yes (x , t) = inr (add x t)
      ... | no miss = inl ((λ x → fst (a x)) , λ i j p →
        sym (snd (a i)) ∙ cong (λ z → f (v z)) p ∙ snd (a j))
        where
        a : (x : Fin l) → Seen x
        a x = force x (λ t → miss (x , t))

    split : (n : ℕ) → Labels n f ⊎ List (suc n)
    split zero = More.next zero ((λ ()) , λ ())
    split (suc n) with split n
    ... | inl (v , t) = inl ((λ x → fsuc (v x)) , λ i j p →
      t i j (fsuc-inj {n} {v i} {v j} p))
    ... | inr u = More.next (suc n) u
