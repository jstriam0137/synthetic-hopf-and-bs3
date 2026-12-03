{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.NormalizedCofaces where

-- The full coface differential preserves the actual intersection of
-- codegeneracy kernels. Everything is uniform in arity, including zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_; _≤ᵗ_; <ᵗ→<; ≤ᵗ→≤)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import HopfInvariantOne.Algebra.CosimplicialDifferential as CD

module AdjacentSum {ℓ} (G : AbGroup ℓ)
  (double-zero : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  open AbGroupStr (G .snd)
  open CD.Summation G

  sum-zero : (n : ℕ) → sumFin n (λ _ → 0g) ≡ 0g
  sum-zero zero = refl
  sum-zero (suc n) = cong (0g +_) (sum-zero n) ∙ +IdL 0g

  cancel : (n : ℕ) (j : F.Fin (suc n)) (f : F.Fin (suc (suc n)) → G .fst) (x : G .fst)
    → f (F.weakenFin j) ≡ x → f (F.suc j) ≡ x
    → ((i : F.Fin (suc (suc n))) → F.toℕ i <ᵗ F.toℕ j → f i ≡ 0g)
    → ((i : F.Fin (suc (suc n))) → suc (F.toℕ j) <ᵗ F.toℕ i → f i ≡ 0g)
    → sumFin (suc (suc n)) f ≡ 0g
  cancel n F.zero f x left right before after =
    cong₂ _+_ left (cong₂ _+_ right
      (sum-cong n (λ i → f (F.suc (F.suc i))) (λ _ → 0g)
        (λ i → after (F.suc (F.suc i)) tt) ∙ sum-zero n))
    ∙ cong (x +_) (+IdR x) ∙ double-zero x
  cancel (suc n) (F.suc j) f x left right before after =
    cong₂ _+_ (before F.zero tt)
      (cancel n j (λ i → f (F.suc i)) x left right
        (λ i ordered → before (F.suc i) ordered)
        (λ i ordered → after (F.suc i) ordered))
    ∙ +IdL 0g

drop-before : {n : ℕ} (i : F.Fin (suc (suc n))) (j : F.Fin n)
  → F.toℕ i ≤ᵗ F.toℕ j
  → Σ[ k ∈ F.Fin (suc n) ] (i ≡ F.weakenFin k) × (F.toℕ k ≤ᵗ F.toℕ j)
drop-before {zero} i ()
drop-before {suc n} F.zero j ordered = F.zero , refl , tt
drop-before {suc n} (F.suc i) F.zero ordered = Empty.rec ordered
drop-before {suc n} (F.suc i) (F.suc j) ordered with drop-before i j ordered
... | k , path , bound = F.suc k , cong F.suc path , bound

drop-after : {n : ℕ} (j i : F.Fin (suc n)) → F.toℕ j <ᵗ F.toℕ i
  → Σ[ k ∈ F.Fin n ] (j ≡ F.weakenFin k) × (F.toℕ k <ᵗ F.toℕ i)
drop-after j F.zero ordered = Empty.rec ordered
drop-after {suc n} F.zero (F.suc i) ordered = F.zero , refl , tt
drop-after {suc n} (F.suc j) (F.suc i) ordered with drop-after j i ordered
... | k , path , bound = F.suc k , cong F.suc path , bound

record Codegeneracies {ℓ} (A : ℕ → AbGroup ℓ) (cofaces : CD.Cofaces A) : Type ℓ where
  open CD.Cofaces cofaces
  field
    codegeneracy : (n : ℕ) → F.Fin (suc n) → AbGroupHom (A (suc n)) (A n)
    left-identity : (n : ℕ) (j : F.Fin (suc n)) (x : A n .fst)
      → codegeneracy n j .fst (face n (F.weakenFin j) .fst x) ≡ x
    right-identity : (n : ℕ) (j : F.Fin (suc n)) (x : A n .fst)
      → codegeneracy n j .fst (face n (F.suc j) .fst x) ≡ x
    earlier : (n : ℕ) (i : F.Fin (suc (suc n))) (j : F.Fin (suc n))
      → F.toℕ i ≤ F.toℕ j → (x : A (suc n) .fst)
      → codegeneracy (suc n) (F.suc j) .fst (face (suc n) (F.weakenFin i) .fst x)
        ≡ face n i .fst (codegeneracy n j .fst x)
    later : (n : ℕ) (i : F.Fin (suc (suc n))) (j : F.Fin (suc n))
      → F.toℕ j < F.toℕ i → (x : A (suc n) .fst)
      → codegeneracy (suc n) (F.weakenFin j) .fst (face (suc n) (F.suc i) .fst x)
        ≡ face n i .fst (codegeneracy n j .fst x)

module Construction {ℓ} (A : ℕ → AbGroup ℓ) (cofaces : CD.Cofaces A)
  (double-zero : (n : ℕ) (x : A n .fst)
    → AbGroupStr._+_ (A n .snd) x x ≡ AbGroupStr.0g (A n .snd))
  (degeneracies : Codegeneracies A cofaces) where
  open CD.Cofaces cofaces
  open Codegeneracies degeneracies
  module Full = CD.Differential A cofaces double-zero

  test : (n : ℕ) → F.Fin n → AbGroupHom (A n) (A (predℕ n))
  test zero ()
  test (suc n) = codegeneracy n

  Normalized : (n : ℕ) → A n .fst → Type ℓ
  Normalized n x = (j : F.Fin n) → test n j .fst x ≡ AbGroupStr.0g (A (predℕ n) .snd)

  isPropNormalized : (n : ℕ) (x : A n .fst) → isProp (Normalized n x)
  isPropNormalized n x = isPropΠ λ j → AbGroupStr.is-set (A (predℕ n) .snd) _ _

  private
    before-zero : (n : ℕ) (j : F.Fin (suc n)) (x : A n .fst) → Normalized n x
      → (i : F.Fin (suc (suc n))) → F.toℕ i <ᵗ F.toℕ j
      → codegeneracy n j .fst (face n i .fst x) ≡ AbGroupStr.0g (A n .snd)
    before-zero n F.zero x normal i ordered = Empty.rec ordered
    before-zero (suc n) (F.suc j) x normal i ordered with drop-before i j ordered
    ... | k , path , bound =
      cong (λ z → codegeneracy (suc n) (F.suc j) .fst (face (suc n) z .fst x)) path
      ∙ earlier n k j (≤ᵗ→≤ bound) x
      ∙ cong (face n k .fst) (normal j)
      ∙ IsGroupHom.pres1 (face n k .snd)

    after-zero : (n : ℕ) (j : F.Fin (suc n)) (x : A n .fst) → Normalized n x
      → (i : F.Fin (suc (suc n))) → suc (F.toℕ j) <ᵗ F.toℕ i
      → codegeneracy n j .fst (face n i .fst x) ≡ AbGroupStr.0g (A n .snd)
    after-zero n j x normal F.zero ordered = Empty.rec ordered
    after-zero zero j x normal (F.suc i) ordered =
      Empty.rec (F.¬Fin0 (drop-after j i ordered .fst))
    after-zero (suc n) j x normal (F.suc i) ordered with drop-after j i ordered
    ... | k , path , bound =
      cong (λ z → codegeneracy (suc n) z .fst (face (suc n) (F.suc i) .fst x)) path
      ∙ later n i k (<ᵗ→< bound) x
      ∙ cong (face n i .fst) (normal k)
      ∙ IsGroupHom.pres1 (face n i .snd)

  preserves-normalized : (n : ℕ) (x : A n .fst)
    → Normalized n x → Normalized (suc n) (Full.d n .fst x)
  preserves-normalized n x normal j =
    CD.HomSummation.preserves-sum (codegeneracy n j) (suc (suc n)) (λ i → face n i .fst x)
    ∙ AdjacentSum.cancel (A n) (double-zero n) n j
        (λ i → codegeneracy n j .fst (face n i .fst x)) x
        (left-identity n j x) (right-identity n j x)
        (before-zero n j x normal) (after-zero n j x normal)

  tests : (n : ℕ) → AbGroupHom (A n) (ΠAbGroup {X = F.Fin n} (λ _ → A (predℕ n)))
  tests n .fst x j = test n j .fst x
  tests n .snd = makeIsGroupHom λ x y → funExt λ j → IsGroupHom.pres· (test n j .snd) x y

  N : ℕ → AbGroup ℓ
  N n = Group→AbGroup (kerGroup (tests n))
    (λ x y → kerGroup≡ (tests n) (AbGroupStr.+Comm (A n .snd) (x .fst) (y .fst)))

  include : (n : ℕ) → AbGroupHom (N n) (A n)
  include n .fst = fst
  include n .snd = makeIsGroupHom (λ _ _ → refl)

  normal : (n : ℕ) (x : N n .fst) → Normalized n (x .fst)
  normal n x j = funExt⁻ (x .snd) j

  d : (n : ℕ) → AbGroupHom (N n) (N (suc n))
  d n .fst x = Full.d n .fst (x .fst) , funExt (preserves-normalized n (x .fst) (normal n x))
  d n .snd = makeIsGroupHom λ x y →
    kerGroup≡ (tests (suc n)) (IsGroupHom.pres· (Full.d n .snd) (x .fst) (y .fst))

  d-squared : (n : ℕ) (x : N n .fst)
    → d (suc n) .fst (d n .fst x) ≡ AbGroupStr.0g (N (suc (suc n)) .snd)
  d-squared n x = kerGroup≡ (tests (suc (suc n))) (Full.d-squared n (x .fst))

  inclusion-square : (n : ℕ) (x : N n .fst)
    → include (suc n) .fst (d n .fst x) ≡ Full.d n .fst (include n .fst x)
  inclusion-square n x = refl
