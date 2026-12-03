{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.CubicPolynomial where

-- A concrete polynomial model of the coaugmented cobar construction on
-- F₂[x,y], with Δx=x⊗1+1⊗x and Δy=y⊗1+x²⊗x+1⊗y.
-- Variables in different tensor slots are distinct. Multiplication in
-- each fixed C^n is polynomial multiplication, not cobar concatenation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as P
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as U
open import Cubical.Tactics.CommRingSolver
open import HopfInvariantOne.Algebra.CubicFrobenius

module Polynomial = P.Construction BoolCR

PolynomialRing : Type₀ → CommRing ℓ-zero
PolynomialRing I = P._[_] BoolCR I

two-zero : (I : Type₀)
  → CommRingStr._+_ (PolynomialRing I .snd)
      (CommRingStr.1r (PolynomialRing I .snd))
      (CommRingStr.1r (PolynomialRing I .snd))
      ≡ CommRingStr.0r (PolynomialRing I .snd)
two-zero I = sym (Polynomial.+HomConst true true)

substitution : {I J : Type₀} → (I → PolynomialRing J .fst)
  → CommRingHom (PolynomialRing I) (PolynomialRing J)
substitution {J = J} = U.inducedHom (PolynomialRing J) (P.constPolynomial BoolCR J)

-- Equality of actual polynomial homomorphisms from their action on
-- coefficients and generators; supplied by the polynomial HIT induction.
hom-agreement : {I J : Type₀}
  (f g : CommRingHom (PolynomialRing I) (PolynomialRing J))
  → ((b : BoolCR .fst) → f .fst (Polynomial.const b) ≡ g .fst (Polynomial.const b))
  → ((i : I) → f .fst (Polynomial.var i) ≡ g .fst (Polynomial.var i))
  → (p : PolynomialRing I .fst) → f .fst p ≡ g .fst p
hom-agreement {I} {J} f g coefficients generators = U.elimProp
  (Jg.is-set _ _) (generators _) (coefficients _)
  (λ {x} {y} px py → fh.pres+ x y ∙ cong₂ Jg._+_ px py ∙ sym (gh.pres+ x y))
  (λ {x} {y} px py → fh.pres· x y ∙ cong₂ Jg._·_ px py ∙ sym (gh.pres· x y))
  where
  module Jg = CommRingStr (PolynomialRing J .snd)
  module fh = IsCommRingHom (f .snd)
  module gh = IsCommRingHom (g .snd)

module PolynomialFrobenius (I : Type₀) where
  module F = CharacteristicTwo (PolynomialRing I) (two-zero I)

  -- Substitution raises the generators separately, hence raises every
  -- monomial in its original tensor slot. Its equality with ring
  -- Frobenius is proved on every polynomial, not just on the certificate.
  onVariables : (n : ℕ) → CommRingHom (PolynomialRing I) (PolynomialRing I)
  onVariables n = substitution (λ v → F.frobenius n (Polynomial.var v))

  frobenius-is-substitution : (n : ℕ) (p : PolynomialRing I .fst)
    → F.frobenius n p ≡ onVariables n .fst p
  frobenius-is-substitution n = hom-agreement (F.frobeniusHom n) (onVariables n)
    (λ { false → IsCommRingHom.pres0 (F.frobeniusHom n .snd)
       ; true → IsCommRingHom.pres1 (F.frobeniusHom n .snd) })
    (λ _ → refl)

data Variables₁ : Type₀ where X Y : Variables₁
data Variables₂ : Type₀ where X₁ Y₁ X₂ Y₂ : Variables₂
data Variables₃ : Type₀ where X₁ Y₁ X₂ Y₂ X₃ Y₃ : Variables₃

C¹ C² C³ : CommRing ℓ-zero
C¹ = PolynomialRing Variables₁
C² = PolynomialRing Variables₂
C³ = PolynomialRing Variables₃

module One where
  open CommRingStr (C¹ .snd) public
  x y : C¹ .fst
  x = Polynomial.var X
  y = Polynomial.var Y

module Two where
  open CommRingStr (C² .snd) public
  x₁ y₁ x₂ y₂ : C² .fst
  x₁ = Polynomial.var X₁
  y₁ = Polynomial.var Y₁
  x₂ = Polynomial.var X₂
  y₂ = Polynomial.var Y₂

module Three where
  open CommRingStr (C³ .snd) public
  x₁ y₁ x₂ y₂ x₃ y₃ : C³ .fst
  x₁ = Polynomial.var X₁
  y₁ = Polynomial.var Y₁
  x₂ = Polynomial.var X₂
  y₂ = Polynomial.var Y₂
  x₃ = Polynomial.var X₃
  y₃ = Polynomial.var Y₃

module F¹ = CharacteristicTwo C¹ (two-zero Variables₁)
module F² = CharacteristicTwo C² (two-zero Variables₂)
module F³ = CharacteristicTwo C³ (two-zero Variables₃)

-- The three degree-one cofaces. The middle one is the actual
-- multiplicative coproduct extending the two Milnor generator formulas.
left₁ delta right₁ : CommRingHom C¹ C²
left₁ = substitution λ { X → Two.x₂ ; Y → Two.y₂ }
delta = substitution λ
  { X → Two.x₁ Two.+ Two.x₂
  ; Y → Two.y₁ Two.+ (Two.x₁ Two.· Two.x₁) Two.· Two.x₂ Two.+ Two.y₂ }
right₁ = substitution λ { X → Two.x₁ ; Y → Two.y₁ }

-- Four degree-two cofaces: insert unit, split left, split right,
-- insert unit. The order of slots is never exchanged.
face₀ face₁ face₂ face₃ : CommRingHom C² C³
face₀ = substitution λ
  { X₁ → Three.x₂ ; Y₁ → Three.y₂ ; X₂ → Three.x₃ ; Y₂ → Three.y₃ }
face₁ = substitution λ
  { X₁ → Three.x₁ Three.+ Three.x₂
  ; Y₁ → Three.y₁ Three.+ (Three.x₁ Three.· Three.x₁) Three.· Three.x₂ Three.+ Three.y₂
  ; X₂ → Three.x₃ ; Y₂ → Three.y₃ }
face₂ = substitution λ
  { X₁ → Three.x₁ ; Y₁ → Three.y₁
  ; X₂ → Three.x₂ Three.+ Three.x₃
  ; Y₂ → Three.y₂ Three.+ (Three.x₂ Three.· Three.x₂) Three.· Three.x₃ Three.+ Three.y₃ }
face₃ = substitution λ
  { X₁ → Three.x₁ ; Y₁ → Three.y₁ ; X₂ → Three.x₂ ; Y₂ → Three.y₂ }

-- Turning ring homomorphisms into additive homomorphisms is explicit.
additiveHom : {I J : Type₀} → CommRingHom (PolynomialRing I) (PolynomialRing J)
  → AbGroupHom (CommRing→AbGroup (PolynomialRing I))
      (CommRing→AbGroup (PolynomialRing J))
additiveHom f = f .fst , makeIsGroupHom (IsCommRingHom.pres+ (f .snd))

d₁Hom : AbGroupHom (CommRing→AbGroup C¹) (CommRing→AbGroup C²)
d₁Hom = addGroupHom (CommRing→AbGroup C¹) (CommRing→AbGroup C²)
  (addGroupHom (CommRing→AbGroup C¹) (CommRing→AbGroup C²)
    (additiveHom left₁) (additiveHom delta)) (additiveHom right₁)

d₂Hom : AbGroupHom (CommRing→AbGroup C²) (CommRing→AbGroup C³)
d₂Hom = addGroupHom (CommRing→AbGroup C²) (CommRing→AbGroup C³)
  (addGroupHom (CommRing→AbGroup C²) (CommRing→AbGroup C³)
    (addGroupHom (CommRing→AbGroup C²) (CommRing→AbGroup C³)
      (additiveHom face₀) (additiveHom face₁)) (additiveHom face₂))
  (additiveHom face₃)

d₁ : C¹ .fst → C² .fst
d₁ = d₁Hom .fst

d₂ : C² .fst → C³ .fst
d₂ = d₂Hom .fst

-- Coassociativity is checked on the actual polynomial generators.
-- The y case needs characteristic two precisely for (x₁+x₂)².
coassociative : (p : C¹ .fst)
  → face₁ .fst (delta .fst p) ≡ face₂ .fst (delta .fst p)
coassociative = hom-agreement (face₁ ∘cr delta) (face₂ ∘cr delta)
  (λ _ → refl) on-variable
  where
  open Three
  on-variable : (v : Variables₁)
    → face₁ .fst (delta .fst (Polynomial.var v))
      ≡ face₂ .fst (delta .fst (Polynomial.var v))
  on-variable X = solve! C³
  on-variable Y =
    cong (λ z → (y₁ + (x₁ · x₁) · x₂ + y₂) + z · x₃ + y₃)
      (F³.square-additive x₁ x₂)
    ∙ rearrange
    where
    rearrange : (y₁ + (x₁ · x₁) · x₂ + y₂)
      + ((x₁ · x₁) + (x₂ · x₂)) · x₃ + y₃
      ≡ y₁ + (x₁ · x₁) · (x₂ + x₃) + (y₂ + (x₂ · x₂) · x₃ + y₃)
    rearrange = solve! C³

face₁-left : (p : C¹ .fst)
  → face₁ .fst (left₁ .fst p) ≡ face₀ .fst (left₁ .fst p)
face₁-left = hom-agreement (face₁ ∘cr left₁) (face₀ ∘cr left₁)
  (λ _ → refl) (λ { X → refl ; Y → refl })

face₂-left : (p : C¹ .fst)
  → face₂ .fst (left₁ .fst p) ≡ face₀ .fst (delta .fst p)
face₂-left = hom-agreement (face₂ ∘cr left₁) (face₀ ∘cr delta)
  (λ _ → refl) (λ { X → refl ; Y → refl })

face₃-left : (p : C¹ .fst)
  → face₃ .fst (left₁ .fst p) ≡ face₀ .fst (right₁ .fst p)
face₃-left = hom-agreement (face₃ ∘cr left₁) (face₀ ∘cr right₁)
  (λ _ → refl) (λ { X → refl ; Y → refl })

face₃-delta : (p : C¹ .fst)
  → face₃ .fst (delta .fst p) ≡ face₁ .fst (right₁ .fst p)
face₃-delta = hom-agreement (face₃ ∘cr delta) (face₁ ∘cr right₁)
  (λ _ → refl) (λ { X → refl ; Y → refl })

face₃-right : (p : C¹ .fst)
  → face₃ .fst (right₁ .fst p) ≡ face₂ .fst (right₁ .fst p)
face₃-right = hom-agreement (face₃ ∘cr right₁) (face₂ ∘cr right₁)
  (λ _ → refl) (λ { X → refl ; Y → refl })

differential-squared : (p : C¹ .fst) → d₂ (d₁ p) ≡ Three.0r
differential-squared p = match-faces ∙ F³.paired-sum-zero a b c d e f
  where
  open Three
  a = face₀ .fst (left₁ .fst p)
  b = face₀ .fst (delta .fst p)
  c = face₀ .fst (right₁ .fst p)
  d = face₁ .fst (delta .fst p)
  e = face₁ .fst (right₁ .fst p)
  f = face₂ .fst (right₁ .fst p)

  match-faces : d₂ (d₁ p)
    ≡ ((a + b) + c) + ((a + d) + e) + ((b + d) + f) + ((c + e) + f)
  match-faces i = ((a + b) + c)
    + ((face₁-left p i + d) + e)
    + ((face₂-left p i + coassociative p (~ i)) + f)
    + ((face₃-left p i + face₃-delta p i) + face₃-right p i)

-- Frobenius commutes with the actual cobar differential, because each
-- coface is a ring homomorphism and Frobenius is additive in this ring.
d₂-frobenius : (n : ℕ) (p : C² .fst)
  → d₂ (F².frobenius n p) ≡ F³.frobenius n (d₂ p)
d₂-frobenius n p =
  (λ i → HomPowers.preserves-frobenius face₀ n p i
    Three.+ HomPowers.preserves-frobenius face₁ n p i
    Three.+ HomPowers.preserves-frobenius face₂ n p i
    Three.+ HomPowers.preserves-frobenius face₃ n p i)
  ∙ sym (F³.frobenius-additive n
      ((face₀ .fst p Three.+ face₁ .fst p) Three.+ face₂ .fst p) (face₃ .fst p)
    ∙ cong (Three._+ (F³.frobenius n (face₃ .fst p)))
      (F³.frobenius-additive n (face₀ .fst p Three.+ face₁ .fst p) (face₂ .fst p)
       ∙ cong (Three._+ (F³.frobenius n (face₂ .fst p)))
          (F³.frobenius-additive n (face₀ .fst p) (face₁ .fst p))))

d₁-frobenius : (n : ℕ) (p : C¹ .fst)
  → d₁ (F¹.frobenius n p) ≡ F².frobenius n (d₁ p)
d₁-frobenius n p =
  (λ i → HomPowers.preserves-frobenius left₁ n p i
    Two.+ HomPowers.preserves-frobenius delta n p i
    Two.+ HomPowers.preserves-frobenius right₁ n p i)
  ∙ sym (F².frobenius-additive n
      (left₁ .fst p Two.+ delta .fst p) (right₁ .fst p)
    ∙ cong (Two._+ (F².frobenius n (right₁ .fst p)))
      (F².frobenius-additive n (left₁ .fst p) (delta .fst p)))
