{-# OPTIONS --safe --cubical #-}

-- Pure group theory for the remaining quaternionic order calculation.
-- No sphere, Hopf, EHP, or order-12 theorem is assumed by this module.
-- The final theorem takes an explicit order-12 certificate for 2*x.
module HopfStable.QuaternionicOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; snotz)
  renaming (_·_ to _×ℕ_; ·-comm to ×ℕ-comm)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.Group.Base

private
  variable
    ℓ : Level

module _ (G : Group ℓ) where
  open GroupStr (snd G)

  pow : ℕ → fst G → fst G
  pow zero x = 1g
  pow (suc n) x = x · pow n x

  pow-unit : (n : ℕ) → pow n 1g ≡ 1g
  pow-unit zero = refl
  pow-unit (suc n) = cong (1g ·_) (pow-unit n) ∙ ·IdL 1g

  pow-add : (n m : ℕ) (x : fst G)
    → pow (n + m) x ≡ pow n x · pow m x
  pow-add zero m x = sym (·IdL (pow m x))
  pow-add (suc n) m x =
    cong (x ·_) (pow-add n m x) ∙ ·Assoc x (pow n x) (pow m x)

  pow-mul : (n m : ℕ) (x : fst G)
    → pow (n ×ℕ m) x ≡ pow n (pow m x)
  pow-mul zero m x = refl
  pow-mul (suc n) m x =
    pow-add m (n ×ℕ m) x ∙ cong (pow m x ·_) (pow-mul n m x)

  pow-swap : (n m : ℕ) (x : fst G)
    → pow n (pow m x) ≡ pow m (pow n x)
  pow-swap n m x =
    sym (pow-mul n m x)
    ∙ cong (λ k → pow k x) (×ℕ-comm n m)
    ∙ pow-mul m n x

  pow-period : (n m : ℕ) (x : fst G)
    → pow n x ≡ 1g → pow (n + m) x ≡ pow m x
  pow-period n m x h =
    pow-add n m x ∙ cong (_· pow m x) h ∙ ·IdL (pow m x)

  pow-two : (x : fst G) → pow 2 x ≡ x · x
  pow-two x = cong (x ·_) (·IdR x)

-- This says that n is positive, kills x, and is the least positive
-- exponent which kills x. In particular it asserts exact order, rather
-- than merely an upper bound or a divisibility relation.
record HasExactOrder (G : Group ℓ) (n : ℕ) (x : fst G) : Type ℓ where
  field
    positive : 0 <ᵗ n
    annihilates : pow G n x ≡ GroupStr.1g (snd G)
    minimal : (k : Fin n)
      → pow G (fst k) x ≡ GroupStr.1g (snd G) → fst k ≡ 0

open HasExactOrder

module _ (G : Group ℓ) (x : fst G)
  (double-order : HasExactOrder G 12 (pow G 2 x)) where
  private
    open GroupStr (snd G)

    double-killed : (n : ℕ) → pow G n x ≡ 1g
      → pow G n (pow G 2 x) ≡ 1g
    double-killed n h =
      pow-swap G n 2 x ∙ cong (pow G 2) h ∙ pow-unit G 2

    low : (k : Fin 12) → pow G (fst k) x ≡ 1g → fst k ≡ 0
    low k h = minimal double-order k (double-killed (fst k) h)

    middle : pow G 12 x ≡ 1g → 12 ≡ 0
    middle h = Empty.rec
      (snotz (minimal double-order (6 , tt)
        (sym (pow-mul G 6 2 x) ∙ h)))

    high : (k : Fin 11) → pow G (13 + fst k) x ≡ 1g
      → 13 + fst k ≡ 0
    high k h = Empty.rec
      (snotz (minimal double-order (suc (fst k) , snd k)
        (sym (pow-period G 12 (suc (fst k)) (pow G 2 x)
          (annihilates double-order))
        ∙ double-killed (13 + fst k) h)))

    minimal24 : (k : Fin 24) → pow G (fst k) x ≡ 1g → fst k ≡ 0
    minimal24 (0 , _) h = refl
    minimal24 (1 , _) = low (1 , tt)
    minimal24 (2 , _) = low (2 , tt)
    minimal24 (3 , _) = low (3 , tt)
    minimal24 (4 , _) = low (4 , tt)
    minimal24 (5 , _) = low (5 , tt)
    minimal24 (6 , _) = low (6 , tt)
    minimal24 (7 , _) = low (7 , tt)
    minimal24 (8 , _) = low (8 , tt)
    minimal24 (9 , _) = low (9 , tt)
    minimal24 (10 , _) = low (10 , tt)
    minimal24 (11 , _) = low (11 , tt)
    minimal24 (12 , _) = middle
    minimal24 (13 , _) = high (0 , tt)
    minimal24 (14 , _) = high (1 , tt)
    minimal24 (15 , _) = high (2 , tt)
    minimal24 (16 , _) = high (3 , tt)
    minimal24 (17 , _) = high (4 , tt)
    minimal24 (18 , _) = high (5 , tt)
    minimal24 (19 , _) = high (6 , tt)
    minimal24 (20 , _) = high (7 , tt)
    minimal24 (suc 20 , _) = high (8 , tt)
    minimal24 (suc (suc 20) , _) = high (9 , tt)
    minimal24 (suc (suc (suc 20)) , _) = high (10 , tt)
    minimal24 (suc (suc (suc (suc (suc (suc (suc (suc
      (suc (suc (suc (suc (suc (suc (suc (suc
      (suc (suc (suc (suc (suc (suc (suc (suc n))))))))))))))))))))))) , ())

  doubleOrder12→order24 : HasExactOrder G 24 x
  positive doubleOrder12→order24 = tt
  annihilates doubleOrder12→order24 =
    pow-mul G 12 2 x ∙ annihilates double-order
  minimal doubleOrder12→order24 = minimal24

-- A convenient interface for an additive homotopy group: provide a
-- torsion element t, the equation x+x=t, and a proof that t has order 12.
-- The topology needed to establish these inputs is intentionally absent.
relationOrder12→order24 : (G : Group ℓ) (x t : fst G)
  → GroupStr._·_ (snd G) x x ≡ t
  → HasExactOrder G 12 t → HasExactOrder G 24 x
relationOrder12→order24 G x t relation order =
  doubleOrder12→order24 G x
    (subst (HasExactOrder G 12) (sym (pow-two G x ∙ relation)) order)
