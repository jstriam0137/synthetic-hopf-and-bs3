{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorMultiplication where

-- Arity transport, units, and associativity for the actual ordered
-- multiplication of Milnor cochains. The successor-target version of
-- Leibniz is identified with ordinary concatenation and transport.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as Fin
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat

open Concat using (left; right; left₊; right₊; leftHom; rightHom; left₊Hom; right₊Hom;
  concatenate; concatenateRightSuc)

rename-compose : {n m k : ℕ} (f : F.Fin n → F.Fin m) (g : F.Fin m → F.Fin k)
  (x : Full.C n .fst)
  → M.renameSlots g .fst (M.renameSlots f .fst x) ≡ M.renameSlots (λ s → g (f s)) .fst x
rename-compose f g = CP.hom-agreement (M.renameSlots g ∘cr M.renameSlots f)
  (M.renameSlots (λ s → g (f s))) (λ _ → refl) (λ _ → refl)

rename-cong : {n m : ℕ} (f g : F.Fin n → F.Fin m)
  → ((s : F.Fin n) → f s ≡ g s) → (x : Full.C n .fst)
  → M.renameSlots f .fst x ≡ M.renameSlots g .fst x
rename-cong f g pointwise = CP.hom-agreement (M.renameSlots f) (M.renameSlots g)
  (λ _ → refl) (λ { (s , k) → cong (λ z → CP.Polynomial.var (z , k)) (pointwise s) })

rename-id : (n : ℕ) (x : Full.C n .fst) → M.renameSlots (λ s → s) .fst x ≡ x
rename-id n = CP.hom-agreement (M.renameSlots (λ s → s)) (idCommRingHom (Full.C n))
  (λ _ → refl) (λ _ → refl)

reindex : {n m : ℕ} → n ≡ m → CommRingHom (Full.C n) (Full.C m)
reindex p = M.renameSlots (subst F.Fin p)

reindex-refl : (n : ℕ) (x : Full.C n .fst) → reindex refl .fst x ≡ x
reindex-refl n x = rename-cong (subst F.Fin refl) (λ s → s)
  (λ s → substRefl {B = F.Fin} s) x ∙ rename-id n x

reindex-is-transport : {n m : ℕ} (p : n ≡ m) (x : Full.C n .fst)
  → reindex p .fst x ≡ subst (λ k → Full.C k .fst) p x
reindex-is-transport {n} p = J
  (λ m p → (x : Full.C n .fst) → reindex p .fst x ≡ subst (λ k → Full.C k .fst) p x)
  (λ x → reindex-refl n x ∙ sym (substRefl {B = λ k → Full.C k .fst} x)) p

cast-number : {n m : ℕ} (p : n ≡ m) (s : F.Fin n)
  → F.toℕ (subst F.Fin p s) ≡ F.toℕ s
cast-number p s = sym (congP (λ _ → F.toℕ) (subst-filler F.Fin p s))

left-number : (n m : ℕ) (s : F.Fin n) → F.toℕ (left n m s) ≡ F.toℕ s
left-number zero m ()
left-number (suc n) m F.zero = refl
left-number (suc n) m (F.suc s) = cong suc (left-number n m s)

left₊-number : (n m : ℕ) (s : F.Fin n) → F.toℕ (left₊ n m s) ≡ F.toℕ s
left₊-number zero m ()
left₊-number (suc n) m F.zero = refl
left₊-number (suc n) m (F.suc s) = cong suc (left₊-number n m s)

right-number : (n m : ℕ) (s : F.Fin m) → F.toℕ (right n m s) ≡ n +ℕ F.toℕ s
right-number zero m s = refl
right-number (suc n) m s = cong suc (right-number n m s)

right₊-number : (n m : ℕ) (s : F.Fin (suc m))
  → F.toℕ (right₊ n m s) ≡ n +ℕ F.toℕ s
right₊-number zero m s = refl
right₊-number (suc n) m s = cong suc (right₊-number n m s)

left-successor-slots : (n m : ℕ) (s : F.Fin n)
  → subst F.Fin (Nat.+-suc n m) (left n (suc m) s) ≡ left₊ n m s
left-successor-slots n m s = Fin.inj-toℕ
  (cast-number (Nat.+-suc n m) (left n (suc m) s)
    ∙ left-number n (suc m) s ∙ sym (left₊-number n m s))

right-successor-slots : (n m : ℕ) (s : F.Fin (suc m))
  → subst F.Fin (Nat.+-suc n m) (right n (suc m) s) ≡ right₊ n m s
right-successor-slots n m s = Fin.inj-toℕ
  (cast-number (Nat.+-suc n m) (right n (suc m) s)
    ∙ right-number n (suc m) s ∙ sym (right₊-number n m s))

left-successor : (n m : ℕ) (a : Full.C n .fst)
  → reindex (Nat.+-suc n m) .fst (leftHom n (suc m) .fst a) ≡ left₊Hom n m .fst a
left-successor n m a = rename-compose (left n (suc m)) (subst F.Fin (Nat.+-suc n m)) a
  ∙ rename-cong (λ s → subst F.Fin (Nat.+-suc n m) (left n (suc m) s))
      (left₊ n m) (left-successor-slots n m) a

right-successor : (n m : ℕ) (b : Full.C (suc m) .fst)
  → reindex (Nat.+-suc n m) .fst (rightHom n (suc m) .fst b) ≡ right₊Hom n m .fst b
right-successor n m b = rename-compose (right n (suc m)) (subst F.Fin (Nat.+-suc n m)) b
  ∙ rename-cong (λ s → subst F.Fin (Nat.+-suc n m) (right n (suc m) s))
      (right₊ n m) (right-successor-slots n m) b

right-successor-concatenation : (n m : ℕ) (a : Full.C n .fst) (b : Full.C (suc m) .fst)
  → reindex (Nat.+-suc n m) .fst (concatenate n (suc m) a b) ≡ concatenateRightSuc n m a b
right-successor-concatenation n m a b =
  IsCommRingHom.pres· (reindex (Nat.+-suc n m) .snd)
    (leftHom n (suc m) .fst a) (rightHom n (suc m) .fst b)
  ∙ cong₂ (CommRingStr._·_ (Full.C (suc (n +ℕ m)) .snd))
      (left-successor n m a) (right-successor n m b)

concatenation-Leibniz : (n m : ℕ) (a : Full.C n .fst) (b : Full.C m .fst)
  → Full.d (n +ℕ m) .fst (concatenate n m a b)
    ≡ CommRingStr._+_ (Full.C (suc (n +ℕ m)) .snd)
        (concatenate (suc n) m (Full.d n .fst a) b)
        (subst (λ k → Full.C k .fst) (Nat.+-suc n m) (concatenate n (suc m) a (Full.d m .fst b)))
concatenation-Leibniz n m a b = Concat.concatenation-Leibniz n m a b
  ∙ cong (CommRingStr._+_ (Full.C (suc (n +ℕ m)) .snd)
      (concatenate (suc n) m (Full.d n .fst a) b))
    (sym (right-successor-concatenation n m a (Full.d m .fst b))
      ∙ reindex-is-transport (Nat.+-suc n m) (concatenate n (suc m) a (Full.d m .fst b)))

unit : Full.C zero .fst
unit = CommRingStr.1r (Full.C zero .snd)

left-unit : (n : ℕ) (a : Full.C n .fst) → concatenate zero n unit a ≡ a
left-unit n a = cong₂ _·_ (IsCommRingHom.pres1 (leftHom zero n .snd)) (rename-id n a)
  ∙ ·IdL a
  where open CommRingStr (Full.C n .snd)

right-unit-slots : (n : ℕ) (s : F.Fin n)
  → subst F.Fin (Nat.+-zero n) (left n zero s) ≡ s
right-unit-slots n s = Fin.inj-toℕ
  (cast-number (Nat.+-zero n) (left n zero s) ∙ left-number n zero s)

right-unit : (n : ℕ) (a : Full.C n .fst)
  → reindex (Nat.+-zero n) .fst (concatenate n zero a unit) ≡ a
right-unit n a = IsCommRingHom.pres· (reindex (Nat.+-zero n) .snd)
    (leftHom n zero .fst a) (rightHom n zero .fst unit)
  ∙ cong₂ _·_
      (rename-compose (left n zero) (subst F.Fin (Nat.+-zero n)) a
       ∙ rename-cong (λ s → subst F.Fin (Nat.+-zero n) (left n zero s))
           (λ s → s) (right-unit-slots n) a ∙ rename-id n a)
      (IsCommRingHom.pres1 ((reindex (Nat.+-zero n) ∘cr rightHom n zero) .snd))
  ∙ ·IdR a
  where open CommRingStr (Full.C n .snd)

associate-left-slots : (n m k : ℕ) (s : F.Fin n)
  → subst F.Fin (Nat.+-assoc n m k) (left n (m +ℕ k) s)
    ≡ left (n +ℕ m) k (left n m s)
associate-left-slots n m k s = Fin.inj-toℕ
  (cast-number (Nat.+-assoc n m k) (left n (m +ℕ k) s) ∙ left-number n (m +ℕ k) s
   ∙ sym (left-number (n +ℕ m) k (left n m s) ∙ left-number n m s))

associate-middle-slots : (n m k : ℕ) (s : F.Fin m)
  → subst F.Fin (Nat.+-assoc n m k) (right n (m +ℕ k) (left m k s))
    ≡ left (n +ℕ m) k (right n m s)
associate-middle-slots n m k s = Fin.inj-toℕ
  (cast-number (Nat.+-assoc n m k) (right n (m +ℕ k) (left m k s))
   ∙ right-number n (m +ℕ k) (left m k s) ∙ cong (n +ℕ_) (left-number m k s)
   ∙ sym (left-number (n +ℕ m) k (right n m s) ∙ right-number n m s))

associate-right-slots : (n m k : ℕ) (s : F.Fin k)
  → subst F.Fin (Nat.+-assoc n m k) (right n (m +ℕ k) (right m k s))
    ≡ right (n +ℕ m) k s
associate-right-slots n m k s = Fin.inj-toℕ
  (cast-number (Nat.+-assoc n m k) (right n (m +ℕ k) (right m k s))
   ∙ right-number n (m +ℕ k) (right m k s) ∙ cong (n +ℕ_) (right-number m k s)
   ∙ Nat.+-assoc n m (F.toℕ s) ∙ sym (right-number (n +ℕ m) k s))

module Associativity (n m k : ℕ) where
  open CommRingStr (Full.C ((n +ℕ m) +ℕ k) .snd)
  castSlots = subst F.Fin (Nat.+-assoc n m k)
  castHom = reindex (Nat.+-assoc n m k)

  first-image : (a : Full.C n .fst)
    → castHom .fst (leftHom n (m +ℕ k) .fst a)
      ≡ leftHom (n +ℕ m) k .fst (leftHom n m .fst a)
  first-image a = rename-compose (left n (m +ℕ k)) castSlots a
    ∙ rename-cong (λ s → castSlots (left n (m +ℕ k) s))
        (λ s → left (n +ℕ m) k (left n m s)) (associate-left-slots n m k) a
    ∙ sym (rename-compose (left n m) (left (n +ℕ m) k) a)

  second-image : (b : Full.C m .fst)
    → castHom .fst (rightHom n (m +ℕ k) .fst (leftHom m k .fst b))
      ≡ leftHom (n +ℕ m) k .fst (rightHom n m .fst b)
  second-image b = cong (castHom .fst) (rename-compose (left m k) (right n (m +ℕ k)) b)
    ∙ rename-compose (λ s → right n (m +ℕ k) (left m k s)) castSlots b
    ∙ rename-cong (λ s → castSlots (right n (m +ℕ k) (left m k s)))
        (λ s → left (n +ℕ m) k (right n m s)) (associate-middle-slots n m k) b
    ∙ sym (rename-compose (right n m) (left (n +ℕ m) k) b)

  third-image : (c : Full.C k .fst)
    → castHom .fst (rightHom n (m +ℕ k) .fst (rightHom m k .fst c))
      ≡ rightHom (n +ℕ m) k .fst c
  third-image c = cong (castHom .fst) (rename-compose (right m k) (right n (m +ℕ k)) c)
    ∙ rename-compose (λ s → right n (m +ℕ k) (right m k s)) castSlots c
    ∙ rename-cong (λ s → castSlots (right n (m +ℕ k) (right m k s)))
        (right (n +ℕ m) k) (associate-right-slots n m k) c

  right-associated-image : (a : Full.C n .fst) (b : Full.C m .fst) (c : Full.C k .fst)
    → castHom .fst (concatenate n (m +ℕ k) a (concatenate m k b c))
      ≡ leftHom (n +ℕ m) k .fst (leftHom n m .fst a)
        · (leftHom (n +ℕ m) k .fst (rightHom n m .fst b) · rightHom (n +ℕ m) k .fst c)
  right-associated-image a b c = IsCommRingHom.pres· (castHom .snd)
      (leftHom n (m +ℕ k) .fst a) (rightHom n (m +ℕ k) .fst (concatenate m k b c))
    ∙ cong₂ _·_ (first-image a)
      (IsCommRingHom.pres· ((castHom ∘cr rightHom n (m +ℕ k)) .snd)
          (leftHom m k .fst b) (rightHom m k .fst c)
       ∙ cong₂ _·_ (second-image b) (third-image c))

  associative : (a : Full.C n .fst) (b : Full.C m .fst) (c : Full.C k .fst)
    → concatenate (n +ℕ m) k (concatenate n m a b) c
      ≡ castHom .fst (concatenate n (m +ℕ k) a (concatenate m k b c))
  associative a b c = cong (_· rightHom (n +ℕ m) k .fst c)
      (IsCommRingHom.pres· (leftHom (n +ℕ m) k .snd) (leftHom n m .fst a) (rightHom n m .fst b))
    ∙ sym (·Assoc (leftHom (n +ℕ m) k .fst (leftHom n m .fst a))
        (leftHom (n +ℕ m) k .fst (rightHom n m .fst b)) (rightHom (n +ℕ m) k .fst c))
    ∙ sym (right-associated-image a b c)

concatenation-associative : (n m k : ℕ)
  (a : Full.C n .fst) (b : Full.C m .fst) (c : Full.C k .fst)
  → concatenate (n +ℕ m) k (concatenate n m a b) c
    ≡ subst (λ r → Full.C r .fst) (Nat.+-assoc n m k)
        (concatenate n (m +ℕ k) a (concatenate m k b c))
concatenation-associative n m k a b c = Associativity.associative n m k a b c
  ∙ reindex-is-transport (Nat.+-assoc n m k) (concatenate n (m +ℕ k) a (concatenate m k b c))
