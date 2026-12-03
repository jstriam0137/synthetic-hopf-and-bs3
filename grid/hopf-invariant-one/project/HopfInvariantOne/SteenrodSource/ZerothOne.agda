{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.ZerothOne where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties hiding (decode)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.Pushout
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.EilenbergMacLane.Order2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.BasicLaws
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (total-family)

open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CoefficientHorner

open PlusBis

-- The universal two-element family becomes trivial after choosing an element.
-- This is used only under its bipointed join, so no element is selected.
element-trivializes : (t : EM ℤ/2 1) → fst (EM₁-ℤ/2→RP∞' t) → t ≡ 0ₖ 1
element-trivializes t x =
  sym (retEq EM₁-ℤ/2≃RP∞' t)
  ∙ cong (invEq EM₁-ℤ/2≃RP∞')
      (sym (cong fst (isContrSiglRP∞' ℓ-zero .snd (EM₁-ℤ/2→RP∞' t , x))))
  ∙ retEq EM₁-ℤ/2≃RP∞' (0ₖ 1)

abstract
  uniform-vanishing : (n : ℕ) (t : EM ℤ/2 1) (v : EM ℤ/2 n)
    → (fst (EM₁-ℤ/2→RP∞' t) → v ≡ 0ₖ n)
    → total-family n v t ≡ 0ₖ (n +' n)
  uniform-vanishing n t v witness =
    cong (subst (EM ℤ/2) (∑RP∞'const (EM₁-ℤ/2→RP∞' t) n))
      (SteenrodFun (EM₁-ℤ/2→RP∞' t) (λ _ → n) .snd (λ _ → v)
        (inrR witness))
    ∙ subst-EM-0ₖ (∑RP∞'const (EM₁-ℤ/2→RP∞' t) n)

universal-self-power-zero : (t : EM ℤ/2 1) → total-family 1 t t ≡ 0ₖ 2
universal-self-power-zero t = uniform-vanishing 1 t t (element-trivializes t)

private
  a₀ : EM ℤ/2 1 → EM ℤ/2 0
  a₀ t = coefficients 1 t .fst .fst

  a₁ : EM ℤ/2 1 → EM ℤ/2 1
  a₁ t = coefficients 1 t .fst .snd

  a₂ : EM ℤ/2 1 → EM ℤ/2 2
  a₂ t = coefficients 1 t .snd

  a₀-zero : (t : EM ℤ/2 1) → a₀ t ≡ 0ₖ {G = ℤ/2} 0
  a₀-zero = EM→Prop ℤ/2 0 (λ _ → AbGroupStr.is-set (ℤ/2 .snd) _ _)
    (cong (λ (v : EM ℤ/2 ˣ 2) → v .fst .fst) (coefficients-zero 1))

  middle-Sq : (p : 0 ≤ 1) (t : EM ℤ/2 1) → Sq 1 0 p t ≡ a₁ t
  middle-Sq p t = coefficients-square 1 0 p t
    ∙ cong (λ q → projˣ (EM ℤ/2) 2 1 q (coefficients 1 t))
      (isProp≤ (SqIneq 1 0 p) (1 , refl))
    ∙ transportRefl (a₁ t)

  reconstruction₂ : (v : EM ℤ/2 ˣ 2) (t : EM ℤ/2 1)
    → decode 2 v t
      ≡ ⌣ₖ₂ {n = 1} {m = 1} t (⌣ₖ₂ {n = 1} {m = 0} t (v .fst .fst) +ₖ v .fst .snd) +ₖ v .snd
  reconstruction₂ v t =
    decode-step 1 v t
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 2})
        (transportRefl (⌣ₖ₂ {n = 1} {m = 1} t (decode 1 (v .fst) t))
          ∙ cong (⌣ₖ₂ {n = 1} {m = 1} t) lower-expansion)
        refl
    where
    lower-expansion : decode 1 (v .fst) t
      ≡ ⌣ₖ₂ {n = 1} {m = 0} t (v .fst .fst) +ₖ v .fst .snd
    lower-expansion = decode-step 0 (v .fst) t
      ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 1})
          (transportRefl (⌣ₖ₂ {n = 1} {m = 0} t (decode 0 (v .fst .fst) t))
            ∙ cong (⌣ₖ₂ {n = 1} {m = 0} t) (decode-zero (v .fst .fst) t))
          refl

  expansion-self : (t : EM ℤ/2 1)
    → total-family 1 t t ≡ ⌣ₖ₂ {n = 1} {m = 1} t (a₁ t) +ₖ ⌣ₖ₂ {n = 1} {m = 1} t t
  expansion-self t =
    sym (coefficients-evaluate 1 t t)
    ∙ reconstruction₂ (coefficients 1 t) t
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 2})
        (cong (⌣ₖ₂ {n = 1} {m = 1} t)
          (cong (_+ₖ a₁ t)
            (cong (⌣ₖ₂ {n = 1} {m = 0} t) (a₀-zero t) ∙ ⌣ₖ-0ₖ {G'' = ℤ/2Ring} 1 0 t)
           ∙ lUnitₖ 1 (a₁ t)))
        (coefficients-top 1 t)

  cancel-char-two : (k : ℕ) (a b : EM ℤ/2 k) → a +ₖ b ≡ 0ₖ k → a ≡ b
  cancel-char-two k a b p =
    sym (rUnitₖ k a)
    ∙ cong (a +ₖ_) (sym (+ₖ≡id-ℤ/2 k b))
    ∙ assocₖ k a b b
    ∙ cong (_+ₖ b) p
    ∙ lUnitₖ k b

  cupped-normalization : (p : 0 ≤ 1) (t : EM ℤ/2 1)
    → ⌣ₖ₂ {n = 1} {m = 1} t (Sq 1 0 p t) ≡ ⌣ₖ₂ {n = 1} {m = 1} t t
  cupped-normalization p t = cong (⌣ₖ₂ {n = 1} {m = 1} t) (middle-Sq p t)
    ∙ cancel-char-two 2 (⌣ₖ₂ {n = 1} {m = 1} t (a₁ t)) (⌣ₖ₂ {n = 1} {m = 1} t t)
        (sym (expansion-self t) ∙ universal-self-power-zero t)

-- Cancel multiplication by the universal class using the actual projective
-- cup equivalence. This proves normalization of the source-defined square.
Sq-zero-degree-one : (p : 0 ≤ 1) (t : EM ℤ/2 1) → Sq 1 0 p t ≡ t
Sq-zero-degree-one p = funExt⁻
  (universal-cup-cancel 1 (Sq 1 0 p) (idfun (EM ℤ/2 1)) (cupped-normalization p))

SqH-zero-degree-one : ∀ {ℓ} {A : Type ℓ} (p : 0 ≤ 1) (u : coHom 1 ℤ/2 A)
  → SqH 1 0 p u ≡ u
SqH-zero-degree-one {A = A} p = ST.elim (λ _ → isSetPathImplicit)
  (λ (f : A → EM ℤ/2 1) → cong ∣_∣₂ (funExt λ x → Sq-zero-degree-one p (f x)))
