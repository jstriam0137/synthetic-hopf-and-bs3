{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialDerivation where

-- A genuine derivation on the free polynomial HIT is constructed from
-- generator values by the dual-number ring. Its square vanishes in
-- characteristic two whenever it vanishes on the generators.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Tactics.CommRingSolver
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as P
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as U
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF

module Dual {ℓ} (R : CommRing ℓ) where
  open CommRingStr (R .snd)

  Carrier : Type ℓ
  Carrier = R .fst × R .fst

  _+D_ _·D_ : Carrier → Carrier → Carrier
  (x , dx) +D (y , dy) = (x + y) , (dx + dy)
  (x , dx) ·D (y , dy) = (x · y) , ((dx · y) + (x · dy))

  negD : Carrier → Carrier
  negD (x , dx) = (- x) , (- dx)

  ring : CommRing ℓ
  ring = makeCommRing (0r , 0r) (1r , 0r) _+D_ _·D_ negD (isSet× is-set is-set)
    (λ x y z → ΣPathP (+Assoc (x .fst) (y .fst) (z .fst) , +Assoc (x .snd) (y .snd) (z .snd)))
    (λ x → ΣPathP (+IdR (x .fst) , +IdR (x .snd)))
    (λ x → ΣPathP (+InvR (x .fst) , +InvR (x .snd)))
    (λ x y → ΣPathP (+Comm (x .fst) (y .fst) , +Comm (x .snd) (y .snd)))
    (λ x y z → ΣPathP (·Assoc (x .fst) (y .fst) (z .fst) , solve! R))
    (λ x → ΣPathP (·IdR (x .fst) , solve! R))
    (λ x y z → ΣPathP (·DistR+ (x .fst) (y .fst) (z .fst) , solve! R))
    (λ x y → ΣPathP (·Comm (x .fst) (y .fst) , solve! R))

  projection : CommRingHom ring R
  projection = fst , makeIsCommRingHom refl (λ _ _ → refl) (λ _ _ → refl)

  constant : CommRingHom R ring
  constant = (λ x → x , 0r) , makeIsCommRingHom refl
    (λ x y → ΣPathP (refl , sym (+IdR 0r)))
    (λ x y → ΣPathP (refl , solve! R))

module SquareZeroPropagation {ℓ} (R : CommRing ℓ)
  (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (derivative : AbGroupHom (CommRing→AbGroup R) (CommRing→AbGroup R))
  (leibniz : (x y : R .fst)
    → let open CommRingStr (R .snd) in
      derivative .fst (x · y) ≡ (derivative .fst x · y) + (x · derivative .fst y)) where
  open CommRingStr (R .snd)
  private
    d = derivative .fst

  product-zero : (x y : R .fst) → d (d x) ≡ 0r → d (d y) ≡ 0r → d (d (x · y)) ≡ 0r
  product-zero x y ddx ddy = cong d (leibniz x y)
    ∙ IsGroupHom.pres· (derivative .snd) (d x · y) (x · d y)
    ∙ cong₂ _+_ (leibniz (d x) y) (leibniz x (d y))
    ∙ cong₂ _+_ (cong (λ z → (z · y) + (d x · d y)) ddx)
        (cong (λ z → (d x · d y) + (x · z)) ddy)
    ∙ cancel x y (d x) (d y)
    where
    cancel : (x y a b : R .fst)
      → ((0r · y) + (a · b)) + ((a · b) + (x · 0r)) ≡ 0r
    cancel x y a b = reorder ∙ CF.CharacteristicTwo.double-zero R two-zero (a · b)
      where
      reorder : ((0r · y) + (a · b)) + ((a · b) + (x · 0r)) ≡ (a · b) + (a · b)
      reorder = solve! R

module Construction (I : Type₀) (onVariables : I → CP.PolynomialRing I .fst) where
  R = CP.PolynomialRing I
  open CommRingStr (R .snd)
  module D = Dual R

  tangent : CommRingHom R D.ring
  tangent = U.inducedHom D.ring (D.constant ∘cr P.constPolynomial BoolCR I)
    (λ i → CP.Polynomial.var i , onVariables i)

  underlying : (p : R .fst) → tangent .fst p .fst ≡ p
  underlying = CP.hom-agreement (D.projection ∘cr tangent) (idCommRingHom R)
    (λ _ → refl) (λ _ → refl)

  d : R .fst → R .fst
  d p = tangent .fst p .snd

  d-variable : (i : I) → d (CP.Polynomial.var i) ≡ onVariables i
  d-variable i = refl

  d-constant : (b : BoolCR .fst) → d (CP.Polynomial.const b) ≡ 0r
  d-constant b = refl

  additive : (x y : R .fst) → d (x + y) ≡ d x + d y
  additive x y = cong snd (IsCommRingHom.pres+ (tangent .snd) x y)

  leibniz : (x y : R .fst) → d (x · y) ≡ (d x · y) + (x · d y)
  leibniz x y = cong snd (IsCommRingHom.pres· (tangent .snd) x y)
    ∙ (λ t → (d x · underlying y t) + (underlying x t · d y))

  hom : AbGroupHom (CommRing→AbGroup R) (CommRing→AbGroup R)
  hom = d , makeIsGroupHom additive

  square-zero : ((i : I) → d (onVariables i) ≡ 0r) → (p : R .fst) → d (d p) ≡ 0r
  square-zero generators = U.elimProp (is-set _ _) (generators _) refl
    (λ {x} {y} px py → cong d (additive x y) ∙ additive (d x) (d y)
      ∙ cong₂ _+_ px py ∙ +IdR 0r)
    (λ {x} {y} px py → SquareZeroPropagation.product-zero R (CP.two-zero I) hom leibniz x y px py)
