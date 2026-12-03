{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialDiagonal where

-- Substituting zero for selected variables is a diagonal projection
-- on the genuine commutative monomial basis. Consequently every
-- monomial selector commutes with this actual polynomial substitution.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using
  (isSetBool; and-comm; and-assoc; and-identityˡ; and-identityʳ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.PolynomialSelection as Selection

module Construction (I : Type₀) where
  module S = Selection.Construction I
  module P = S.Presentation
  open P using (Monomial; monomial-value)
  private
    R = CP.PolynomialRing I
    A = CommRing→AbGroup R
  module R = CommRingStr (R .snd)
  module RT = RingTheory (CommRing→Ring R)

  additive-agreement : ∀ {ℓ} (G : AbGroup ℓ) (f g : AbGroupHom A G)
    → ((m : Monomial) → f .fst (monomial-value m) ≡ g .fst (monomial-value m))
    → (x : R .fst) → f .fst x ≡ g .fst x
  additive-agreement G f g on-monomial x =
    cong (f .fst) (sym (P.decode-encode x))
    ∙ S.S.hom-agreement G (compGroupHom P.decode-additive f)
        (compGroupHom P.decode-additive g) on-basis (P.encode .fst x)
    ∙ cong (g .fst) (P.decode-encode x)
    where
    on-basis : (m : Monomial) (b : Bool)
      → f .fst (P.decode (P.base m b)) ≡ g .fst (P.decode (P.base m b))
    on-basis m false = cong (f .fst) (RT.0LeftAnnihilates (monomial-value m))
      ∙ IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (g .snd))
      ∙ cong (g .fst) (sym (RT.0LeftAnnihilates (monomial-value m)))
    on-basis m true = cong (f .fst) (R.·IdL (monomial-value m))
      ∙ on-monomial m ∙ cong (g .fst) (sym (R.·IdL (monomial-value m)))

  select-compose : (a b : Monomial → Bool) (x : R .fst)
    → S.select a .fst (S.select b .fst x) ≡ S.select (λ m → a m and b m) .fst x
  select-compose a b x = cong P.decode
    (cong (S.S.select a .fst) (P.encode-decode (S.S.select b .fst (P.encode .fst x)))
      ∙ S.S.select-compose a b (P.encode .fst x))

  select-cong : (a b : Monomial → Bool) → ((m : Monomial) → a m ≡ b m)
    → (x : R .fst) → S.select a .fst x ≡ S.select b .fst x
  select-cong a b equal x = cong P.decode (S.S.select-cong a b equal (P.encode .fst x))

  select-commutes : (a b : Monomial → Bool) (x : R .fst)
    → S.select a .fst (S.select b .fst x) ≡ S.select b .fst (S.select a .fst x)
  select-commutes a b x = select-compose a b x
    ∙ select-cong (λ m → a m and b m) (λ m → b m and a m)
        (λ m → and-comm (a m) (b m)) x
    ∙ sym (select-compose b a x)

  conditional : Bool → R .fst → R .fst
  conditional false x = R.0r
  conditional true x = x

  conditional-product : (b c : Bool) (x y : R .fst)
    → conditional b x R.· conditional c y ≡ conditional (b and c) (x R.· y)
  conditional-product false c x y = RT.0LeftAnnihilates (conditional c y)
  conditional-product true false x y = RT.0RightAnnihilates x
  conditional-product true true x y = refl

  select-monomial : (keep : Monomial → Bool) (m : Monomial)
    → S.select keep .fst (monomial-value m) ≡ conditional (keep m) (monomial-value m)
  select-monomial keep m = cases (keep m) refl
    where
    cases : (b : Bool) → keep m ≡ b
      → S.select keep .fst (monomial-value m) ≡ conditional b (monomial-value m)
    cases false omitted = S.select-excluded keep m omitted
    cases true chosen = S.select-included keep m chosen

  module Erasure (keep : I → Bool) where
    allKept : Monomial → Bool
    allKept = FCM.Rec.f isSetBool keep true _and_
      and-comm and-identityʳ and-identityˡ and-assoc

    hom : CommRingHom R R
    hom = CP.substitution (λ i → conditional (keep i) (CP.Polynomial.var i))

    on-monomial : (m : Monomial)
      → hom .fst (monomial-value m) ≡ conditional (allKept m) (monomial-value m)
    on-monomial = FCM.ElimProp.f (R.is-set _ _) (λ _ → refl)
      (IsCommRingHom.pres1 (hom .snd))
      (λ {x} {y} px py → IsCommRingHom.pres· (hom .snd) (monomial-value x) (monomial-value y)
        ∙ cong₂ R._·_ px py
        ∙ conditional-product (allKept x) (allKept y) (monomial-value x) (monomial-value y))

    is-selection : (x : R .fst) → hom .fst x ≡ S.select allKept .fst x
    is-selection = additive-agreement A (CP.additiveHom hom) (S.select allKept)
      (λ m → on-monomial m ∙ sym (select-monomial allKept m))

    commutes : (selected : Monomial → Bool) (x : R .fst)
      → hom .fst (S.select selected .fst x) ≡ S.select selected .fst (hom .fst x)
    commutes selected x = is-selection (S.select selected .fst x)
      ∙ select-commutes allKept selected x
      ∙ cong (S.select selected .fst) (sym (is-selection x))

    preserves-kernel : (selected : Monomial → Bool) (x : R .fst)
      → hom .fst x ≡ R.0r → hom .fst (S.select selected .fst x) ≡ R.0r
    preserves-kernel selected x killed = commutes selected x
      ∙ cong (S.select selected .fst) killed ∙ IsGroupHom.pres1 (S.select selected .snd)
