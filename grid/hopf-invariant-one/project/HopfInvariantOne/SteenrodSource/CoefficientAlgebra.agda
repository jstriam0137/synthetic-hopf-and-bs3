{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import HopfInvariantOne.SteenrodSource.Cubical.Data.FinData.DepFinVec
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.EilenbergMacLane.Order2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base

open PlusBis

-- The source has two coefficient presentations: a nested finite product,
-- which defines Sq, and a bounded sequence, which carries its explicit
-- Cauchy convolution. These lemmas identify the actual isomorphisms.
inverse-presentation : (n : ℕ) (v : ΠDepFinVec (EM∙ ℤ/2) n)
  → Iso.inv (RP→EM-ℤ/2-CharacIso' n) v
    ≡ Iso.inv (RP→EM-ℤ/2-CharacIso n)
        (Iso.fun (ΠDepFinVec≅× n (EM∙ ℤ/2)) v)
inverse-presentation zero v = refl
inverse-presentation (suc n) v = funExt λ t →
  cong (λ z → subst (EM ℤ/2) (+'-suc₁ n) (⌣ₖ₂ t z) +ₖ fst v (suc n))
    (funExt⁻ (inverse-presentation n (ΠDepFinVec↓ n (EM∙ ℤ/2) v)) t)

forward-presentation : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n)
  → Iso.fun (RP→EM-ℤ/2-CharacIso n) f
    ≡ Iso.fun (ΠDepFinVec≅× n (EM∙ ℤ/2))
        (Iso.fun (RP→EM-ℤ/2-CharacIso' n) f)
forward-presentation n f =
  cong (Iso.fun (RP→EM-ℤ/2-CharacIso n))
    (sym (Iso.ret (RP→EM-ℤ/2-CharacIso' n) f)
      ∙ inverse-presentation n (Iso.fun (RP→EM-ℤ/2-CharacIso' n) f))
  ∙ Iso.sec (RP→EM-ℤ/2-CharacIso n) _

last-presentation : ∀ {ℓ} (A : ℕ → Pointed ℓ) (n : ℕ)
  (v : ΠDepFinVec A n)
  → lastˣ (fst ∘ A) n (Iso.fun (ΠDepFinVec≅× n A) v) ≡ fst v n
last-presentation A zero v = refl
last-presentation A (suc n) v = refl

projection-presentation : ∀ {ℓ} (A : ℕ → Pointed ℓ) (n m : ℕ)
  (p : m ≤ n) (v : ΠDepFinVec A n)
  → projˣ (fst ∘ A) n m p (Iso.fun (ΠDepFinVec≅× n A) v) ≡ fst v m
projection-presentation A n m (zero , p) v =
  cong (subst (fst ∘ A) (sym p)) (last-presentation A n v)
  ∙ fromPathP (cong (fst v) (sym p))
projection-presentation A zero m (suc d , p) v = Empty.rec (snotz p)
projection-presentation A (suc n) m (suc d , p) v =
  projection-presentation A n m (d , cong predℕ p) (ΠDepFinVec↓ n A v)
  ∙ ΠDepFinVec↓₁≡ n A v m (d , cong predℕ p)

coefficient-presentation : (n m : ℕ) (p : m ≤ n)
  (f : EM ℤ/2 1 → EM ℤ/2 n)
  → projˣ (EM ℤ/2) n m p (Iso.fun (RP→EM-ℤ/2-CharacIso n) f)
    ≡ fst (Iso.fun (RP→EM-ℤ/2-CharacIso' n) f) m
coefficient-presentation n m p f =
  cong (projˣ (EM ℤ/2) n m p) (forward-presentation n f)
  ∙ projection-presentation (EM∙ ℤ/2) n m p
      (Iso.fun (RP→EM-ℤ/2-CharacIso' n) f)

total-family : (n : ℕ) → EM ℤ/2 n → EM ℤ/2 1 → EM ℤ/2 (n +' n)
total-family n x t =
  subst (EM ℤ/2) (∑RP∞'const (EM₁-ℤ/2→RP∞' t) n)
    (S (EM₁-ℤ/2→RP∞' t) (λ _ → n) (λ _ → x))

Sq-coefficient : (n i : ℕ) (p : i ≤ n) (x : EM ℤ/2 n)
  → Sq n i p x
    ≡ fst (Iso.fun (RP→EM-ℤ/2-CharacIso' (n +' n)) (total-family n x)) (i +' n)
Sq-coefficient n i p x =
  coefficient-presentation (n +' n) (i +' n) (SqIneq n i p) (total-family n x)

-- Addition in one fixed EM degree is an abelian H-space operation.
-- Only its proved paths are used; no set truncation is silently imposed.
shuffle-addition : (k : ℕ) (a b c d : EM ℤ/2 k)
  → (a +ₖ b) +ₖ (c +ₖ d) ≡ (a +ₖ c) +ₖ (b +ₖ d)
shuffle-addition k a b c d =
  sym (assocₖ k a b (c +ₖ d))
  ∙ cong (a +ₖ_) (assocₖ k b c d)
  ∙ cong (λ z → a +ₖ (z +ₖ d)) (commₖ k b c)
  ∙ cong (a +ₖ_) (sym (assocₖ k c b d))
  ∙ assocₖ k a c (b +ₖ d)

-- A degree transport preserves the actual addition by path induction.
transport-addition : {n m : ℕ} (p : n ≡ m) (x y : EM ℤ/2 n)
  → subst (EM ℤ/2) p (x +ₖ y)
    ≡ subst (EM ℤ/2) p x +ₖ subst (EM ℤ/2) p y
transport-addition {n} = J
  (λ m p → (x y : EM ℤ/2 n)
    → subst (EM ℤ/2) p (x +ₖ y)
      ≡ subst (EM ℤ/2) p x +ₖ subst (EM ℤ/2) p y)
  (λ x y → transportRefl (x +ₖ y)
    ∙ sym (cong₂ (_+ₖ_ {G = ℤ/2} {n = n}) (transportRefl x) (transportRefl y)))

sum-helper-additive : (k b : ℕ)
  (f g : (j : ℕ) → j ≤ b → EM ℤ/2 k)
  (j : ℕ) (p : j ≤ b)
  → sum-helper≤ b (λ a q → f a q +ₖ g a q) _+ₖ_ j p
    ≡ sum-helper≤ b f _+ₖ_ j p +ₖ sum-helper≤ b g _+ₖ_ j p
sum-helper-additive k b f g zero p = refl
sum-helper-additive k b f g (suc j) p =
  cong (_+ₖ (f (suc j) p +ₖ g (suc j) p))
    (sum-helper-additive k b f g j (≤-trans (1 , refl) p))
  ∙ shuffle-addition k _ _ _ _

sum-additive-right : (f g h : (n : ℕ) → EM ℤ/2 n) (k : ℕ)
  → sum _+ₖ_ ⌣ₖ₂' f (λ j → g j +ₖ h j) k
    ≡ sum _+ₖ_ ⌣ₖ₂' f g k +ₖ sum _+ₖ_ ⌣ₖ₂' f h k
sum-additive-right f g h k =
  cong (λ u → sum-helper≤ k u (_+ₖ_ {G = ℤ/2} {n = k}) k (0 , refl))
    (funExt λ j → funExt λ p →
      cong (subst (EM ℤ/2) (snd p)) (distrL⌣ₖ₂' (fst p) j (f (fst p)) (g j) (h j))
      ∙ transport-addition (snd p) _ _)
  ∙ sum-helper-additive k k _ _ k (0 , refl)

inverse-additive : (n : ℕ) (v w : ΠDepFinVec (EM∙ ℤ/2) n) (t : EM ℤ/2 1)
  → Iso.inv (RP→EM-ℤ/2-CharacIso' n) (+ΠDepFinVec n v w) t
    ≡ Iso.inv (RP→EM-ℤ/2-CharacIso' n) v t
      +ₖ Iso.inv (RP→EM-ℤ/2-CharacIso' n) w t
inverse-additive n v w t =
  RP→EM-ℤ/2-CharacIso'-expl' n (+ΠDepFinVec n v w) t
  ∙ sum-additive-right (expEM₁ t) (fst v) (fst w) n
  ∙ sym (cong₂ (_+ₖ_ {G = ℤ/2} {n = n})
      (RP→EM-ℤ/2-CharacIso'-expl' n v t)
      (RP→EM-ℤ/2-CharacIso'-expl' n w t))

forward-additive : (n : ℕ) (f g : EM ℤ/2 1 → EM ℤ/2 n)
  → Iso.fun (RP→EM-ℤ/2-CharacIso' n) (λ t → f t +ₖ g t)
    ≡ +ΠDepFinVec n (Iso.fun (RP→EM-ℤ/2-CharacIso' n) f)
                       (Iso.fun (RP→EM-ℤ/2-CharacIso' n) g)
forward-additive n f g =
  cong (Iso.fun (RP→EM-ℤ/2-CharacIso' n))
    (sym (funExt λ t → inverse-additive n _ _ t
      ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = n})
          (funExt⁻ (Iso.ret (RP→EM-ℤ/2-CharacIso' n) f) t)
          (funExt⁻ (Iso.ret (RP→EM-ℤ/2-CharacIso' n) g) t)))
  ∙ Iso.sec (RP→EM-ℤ/2-CharacIso' n) _
