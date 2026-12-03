{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.BasicLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.Pushout
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.EilenbergMacLane.Order2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base

open PlusBis

-- The final coefficient of the projective-space decomposition is evaluation
-- at its basepoint. This is a property of the actual source isomorphism.
characteristic-last : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n)
  → lastˣ (EM ℤ/2) n (Iso.fun (RP→EM-ℤ/2-CharacIso n) f) ≡ f (0ₖ 1)
characteristic-last zero f = refl
characteristic-last (suc n) f = refl

projection-last : ∀ {ℓ} (A : ℕ → Type ℓ) (n : ℕ)
  (p : n ≤ n) (x : A ˣ n) → projˣ A n n p x ≡ lastˣ A n x
projection-last A n p x =
  cong (λ q → projˣ A n n q x) (isProp≤ p (0 , refl))
  ∙ transportRefl (lastˣ A n x)

total-top : (n : ℕ) (x : EM ℤ/2 n)
  → lastˣ (EM ℤ/2) (n +' n) (SqTot n x) ≡ ⌣ₖ₂ x x
total-top n x = characteristic-last (n +' n) _
  ∙ cong (λ p → subst (EM ℤ/2) p
                    (S (RP∞'∙ ℓ-zero) (λ _ → n) (λ _ → x)))
      (isSetℕ _ _ (∑RP∞'const (RP∞'∙ ℓ-zero) n) refl)
  ∙ transportRefl _
  ∙ SteenrodFunBool (λ _ → n) (λ _ → x)

-- Actual top-square identity, with the original operation and coefficient
-- extraction. No square-law interface is assumed.
Sq-top : (n : ℕ) (p : n ≤ n) (x : EM ℤ/2 n)
  → Sq n n p x ≡ ⌣ₖ₂ x x
Sq-top n p x =
  projection-last (EM ℤ/2) (n +' n) (SqIneq n n p) (SqTot n x)
  ∙ total-top n x

-- The stored bipointed unordered-join structure gives a canonical zero
-- witness: the right constructor accepts the constant family of reflexivity
-- paths, so no element of the unordered pair is chosen.
S-zero : (X : RP∞' ℓ-zero) (n : fst X → ℕ)
  → S X n (λ x → 0ₖ (n x)) ≡ 0ₖ (∑RP∞' X n)
S-zero X n = SteenrodFun X n .snd (λ x → 0ₖ (n x))
  (inrR (λ _ → refl))

SqTot-zero : (n : ℕ) → SqTot n (0ₖ n) ≡ EM-ℤ/2ˣ∙ (n +' n)
SqTot-zero n =
  cong (Iso.fun (RP→EM-ℤ/2-CharacIso (n +' n)))
    (funExt λ t →
      cong (subst (EM ℤ/2) (∑RP∞'const (EM₁-ℤ/2→RP∞' t) n))
        (S-zero (EM₁-ℤ/2→RP∞' t) (λ _ → n))
      ∙ subst-EM-0ₖ (∑RP∞'const (EM₁-ℤ/2→RP∞' t) n))
  ∙ RP→EM-ℤ/2-CharacIso∙ (n +' n)

last-zero : (n : ℕ) → lastˣ (EM ℤ/2) n (EM-ℤ/2ˣ∙ n) ≡ 0ₖ n
last-zero zero = refl
last-zero (suc n) = refl

projection-zero : (n m : ℕ) (p : m ≤ n)
  → projˣ (EM ℤ/2) n m p (EM-ℤ/2ˣ∙ n) ≡ 0ₖ m
projection-zero n m (zero , p) =
  cong (subst (EM ℤ/2) (sym p)) (last-zero n)
  ∙ subst-EM-0ₖ (sym p)
projection-zero zero m (suc d , p) = Empty.rec (snotz p)
projection-zero (suc n) m (suc d , p) =
  projection-zero n m (d , cong predℕ p)

Sq-zero : (n i : ℕ) (p : i ≤ n)
  → Sq n i p (0ₖ n) ≡ 0ₖ (i +' n)
Sq-zero n i p =
  cong (projˣ (EM ℤ/2) (n +' n) (i +' n) (SqIneq n i p)) (SqTot-zero n)
  ∙ projection-zero (n +' n) (i +' n) (SqIneq n i p)

-- The corresponding natural cohomology operations on actual set-truncated
-- mapping spaces. Additivity and the Adem laws are separate obligations.
SqH : ∀ {ℓ} {A : Type ℓ} (n i : ℕ) → i ≤ n
  → coHom n ℤ/2 A → coHom (i +' n) ℤ/2 A
SqH n i p = ST.map (λ f x → Sq n i p (f x))

SqH-zero : ∀ {ℓ} {A : Type ℓ} (n i : ℕ) (p : i ≤ n)
  → SqH {A = A} n i p (0ₕ n) ≡ 0ₕ (i +' n)
SqH-zero n i p = cong ∣_∣₂ (funExt λ _ → Sq-zero n i p)

SqH-natural : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
  (f : A → B) (n i : ℕ) (p : i ≤ n) (u : coHom n ℤ/2 B)
  → coHomFun (i +' n) f (SqH n i p u) ≡ SqH n i p (coHomFun n f u)
SqH-natural f n i p = ST.elim (λ _ → isSetPathImplicit) (λ _ → refl)

SqH-top : ∀ {ℓ} {A : Type ℓ} (n : ℕ) (p : n ≤ n)
  (u : coHom n ℤ/2 A) → SqH n n p u ≡ _⌣_ {G'' = ℤ/2Ring} u u
SqH-top n p = ST.elim (λ _ → isSetPathImplicit)
  (λ f → cong ∣_∣₂ (funExt λ x → Sq-top n p (f x)))
