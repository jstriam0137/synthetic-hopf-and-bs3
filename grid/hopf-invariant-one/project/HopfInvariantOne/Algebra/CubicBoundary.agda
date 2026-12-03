{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.CubicBoundary where

-- The supplied addendum's cubic boundary, in a concrete characteristic-
-- two polynomial cobar model, uniform in every Frobenius exponent 2^n.
-- Tensor-slot order is explicit and is preserved throughout this proof.
-- Identification with the full Steenrod dual and its normalized Ext
-- complex is a separate theorem, not an assumption of this module.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Tactics.CommRingSolver
open import HopfInvariantOne.Algebra.CubicFrobenius
open import HopfInvariantOne.Algebra.CubicPolynomial
open import HopfInvariantOne.Algebra.CubicConcatenation

private
  module PF² = PolynomialFrobenius Variables₂
  module PF³ = PolynomialFrobenius Variables₃
  module E² = Exponentiation C²

-- h_n in any fixed tensor slot is x raised to 2^n. The source below is
-- [y^p|y^p]+[x^(2p)|(xy)^p]+[(yx²)^p|x^p], for p=2^n.
cubic-source : ℕ → C² .fst
cubic-source n = F².cubic-source-expression
  (F².frobenius n Two.x₁) (F².frobenius n Two.y₁)
  (F².frobenius n Two.x₂) (F².frobenius n Two.y₂)

cubic-source-explicit-powers : (n : ℕ)
  → cubic-source n ≡ F².cubic-source-expression
      (Two.x₁ E².^ twoPower n) (Two.y₁ E².^ twoPower n)
      (Two.x₂ E².^ twoPower n) (Two.y₂ E².^ twoPower n)
cubic-source-explicit-powers n i = F².cubic-source-expression
  (F².frobenius-is-power n Two.x₁ i) (F².frobenius-is-power n Two.y₁ i)
  (F².frobenius-is-power n Two.x₂ i) (F².frobenius-is-power n Two.y₂ i)

-- [h_(n+1)|h_(n+1)|h_(n+1)] + [h_(n+2)|h_n|h_n].
-- In the addendum n=j-1, so this is its h_j³+h_(j+1)h_(j-1)².
cubic-target : ℕ → C³ .fst
cubic-target n =
  (F³.frobenius (suc n) Three.x₁
    Three.· F³.frobenius (suc n) Three.x₂
    Three.· F³.frobenius (suc n) Three.x₃)
  Three.+ (F³.frobenius (suc (suc n)) Three.x₁
    Three.· F³.frobenius n Three.x₂
    Three.· F³.frobenius n Three.x₃)

cubic-boundary-base : d₂ (cubic-source 0) ≡ cubic-target 0
cubic-boundary-base = F³.cubic-expansion
  Three.x₁ Three.y₁ Three.x₂ Three.y₂ Three.x₃ Three.y₃

cubic-boundary : (n : ℕ) → d₂ (cubic-source n) ≡ cubic-target n
cubic-boundary n =
  cong d₂ (sym (PF².frobenius-is-substitution n (cubic-source 0)))
  ∙ d₂-frobenius n (cubic-source 0)
  ∙ cong (F³.frobenius n) cubic-boundary-base
  ∙ PF³.frobenius-is-substitution n (cubic-target 0)

-- Primitive generators and their elementary boundaries. These are
-- proved using the actual coproduct substitutions, including their
-- Frobenius compatibility, rather than assuming an Ext multiplication.
h : ℕ → C¹ .fst
h n = F¹.frobenius n One.x

private
  x-is-primitive : d₁ One.x ≡ Two.0r
  x-is-primitive = rearrange ∙ F².double-zero (Two.x₁ Two.+ Two.x₂)
    where
    open Two
    rearrange : x₂ + (x₁ + x₂) + x₁ ≡ (x₁ + x₂) + (x₁ + x₂)
    rearrange = solve! C²

h-is-cocycle : (n : ℕ) → d₁ (h n) ≡ Two.0r
h-is-cocycle n = d₁-frobenius n One.x
  ∙ cong (F².frobenius n) x-is-primitive
  ∙ IsCommRingHom.pres0 (F².frobeniusHom n .snd)

delta-h : (n : ℕ)
  → delta .fst (h n) ≡ F².frobenius n Two.x₁ Two.+ F².frobenius n Two.x₂
delta-h n = HomPowers.preserves-frobenius delta n One.x
  ∙ F².frobenius-additive n Two.x₁ Two.x₂

commutation-source : ℕ → ℕ → C¹ .fst
commutation-source i j = h i One.· h j

commutation-target : ℕ → ℕ → C² .fst
commutation-target i j =
  F².frobenius i Two.x₁ Two.· F².frobenius j Two.x₂
  Two.+ (F².frobenius j Two.x₁ Two.· F².frobenius i Two.x₂)

-- d[x^(2^i+2^j)] = [h_i|h_j]+[h_j|h_i], including i=j.
-- Equality of the two words is not imposed; their sum is a boundary.
primitive-commutation-boundary : (i j : ℕ)
  → d₁ (commutation-source i j) ≡ commutation-target i j
primitive-commutation-boundary i j = expand ∙ cancel
  where
  open Two
  a = F².frobenius i x₁
  b = F².frobenius i x₂
  c = F².frobenius j x₁
  d = F².frobenius j x₂

  expand : d₁ (commutation-source i j)
    ≡ (b · d) + ((a + b) · (c + d)) + (a · c)
  expand =
    (λ k → IsCommRingHom.pres· (left₁ .snd) (h i) (h j) k
      + IsCommRingHom.pres· (delta .snd) (h i) (h j) k
      + IsCommRingHom.pres· (right₁ .snd) (h i) (h j) k)
    ∙ (λ k →
      (HomPowers.preserves-frobenius left₁ i One.x k
        · HomPowers.preserves-frobenius left₁ j One.x k)
      + (delta-h i k · delta-h j k)
      + (HomPowers.preserves-frobenius right₁ i One.x k
        · HomPowers.preserves-frobenius right₁ j One.x k))

  cancel : (b · d) + ((a + b) · (c + d)) + (a · c) ≡ (a · d) + (c · b)
  cancel = rearrange
    ∙ cong (((a · d) + (c · b)) +_) (F².double-zero ((a · c) + (b · d)))
    ∙ +IdR ((a · d) + (c · b))
    where
    rearrange : (b · d) + ((a + b) · (c + d)) + (a · c)
      ≡ ((a · d) + (c · b)) + (((a · c) + (b · d)) + ((a · c) + (b · d)))
    rearrange = solve! C²

private
  y-boundary : d₁ One.y ≡ (Two.x₁ Two.· Two.x₁) Two.· Two.x₂
  y-boundary = rearrange
    ∙ cong (((Two.x₁ Two.· Two.x₁) Two.· Two.x₂) Two.+_)
      (F².double-zero (Two.y₁ Two.+ Two.y₂))
    ∙ Two.+IdR _
    where
    open Two
    rearrange : y₂ + (y₁ + (x₁ · x₁) · x₂ + y₂) + y₁
      ≡ ((x₁ · x₁) · x₂) + ((y₁ + y₂) + (y₁ + y₂))
    rearrange = solve! C²

adjacent-boundary : (n : ℕ)
  → d₁ (F¹.frobenius n One.y)
    ≡ F².frobenius (suc n) Two.x₁ Two.· F².frobenius n Two.x₂
adjacent-boundary n = d₁-frobenius n One.y
  ∙ cong (F².frobenius n) y-boundary
  ∙ PF².frobenius-is-substitution n ((Two.x₁ Two.· Two.x₁) Two.· Two.x₂)

primitive-commutation-as-words : (i j : ℕ)
  → d₁ (commutation-source i j) ≡ word₂ (h i) (h j) Two.+ word₂ (h j) (h i)
primitive-commutation-as-words i j = primitive-commutation-boundary i j
  ∙ sym (cong₂ Two._+_ (word₂-frobenius-x i j) (word₂-frobenius-x j i))

commutation-in-first-two-slots : (i j k : ℕ)
  → d₂ (word₂ (commutation-source i j) (h k))
    ≡ word₃ (h i) (h j) (h k) Three.+ word₃ (h j) (h i) (h k)
commutation-in-first-two-slots i j k =
  d₂-with-right-cocycle (commutation-source i j) (h k) (h-is-cocycle k)
  ∙ cong (λ z → concat₂₁ z (h k)) (primitive-commutation-as-words i j)
  ∙ concat₂₁-additive (word₂ (h i) (h j)) (word₂ (h j) (h i)) (h k)
  ∙ cong₂ Three._+_ (concat₂₁-word₂ (h i) (h j) (h k))
      (concat₂₁-word₂ (h j) (h i) (h k))

commutation-in-last-two-slots : (i j k : ℕ)
  → d₂ (word₂ (h i) (commutation-source j k))
    ≡ word₃ (h i) (h j) (h k) Three.+ word₃ (h i) (h k) (h j)
commutation-in-last-two-slots i j k =
  d₂-with-left-cocycle (h i) (commutation-source j k) (h-is-cocycle i)
  ∙ cong (concat₁₂ (h i)) (primitive-commutation-as-words j k)
  ∙ concat₁₂-additive (h i) (word₂ (h j) (h k)) (word₂ (h k) (h j))
  ∙ cong₂ Three._+_ (concat₁₂-word₂ (h i) (h j) (h k))
      (concat₁₂-word₂ (h i) (h k) (h j))

rotation-source : ℕ → ℕ → C² .fst
rotation-source i j = word₂ (commutation-source j i) (h i)
  Two.+ word₂ (h i) (commutation-source j i)

-- Moving a primitive from the first slot to the third is itself an
-- explicit boundary, obtained by two adjacent commutations and Leibniz.
rotation-boundary : (i j : ℕ)
  → d₂ (rotation-source i j)
    ≡ word₃ (h j) (h i) (h i) Three.+ word₃ (h i) (h i) (h j)
rotation-boundary i j =
  IsGroupHom.pres· (d₂Hom .snd)
    (word₂ (commutation-source j i) (h i)) (word₂ (h i) (commutation-source j i))
  ∙ cong₂ Three._+_ (commutation-in-first-two-slots j i i)
      (commutation-in-last-two-slots i j i)
  ∙ F³.cancel-middle-pair
      (word₃ (h j) (h i) (h i)) (word₃ (h i) (h j) (h i)) (word₃ (h i) (h i) (h j))

cubic-boundary-as-words : (n : ℕ)
  → d₂ (cubic-source n)
    ≡ word₃ (h (suc n)) (h (suc n)) (h (suc n))
      Three.+ word₃ (h (suc (suc n))) (h n) (h n)
cubic-boundary-as-words n = cubic-boundary n
  ∙ sym (cong₂ Three._+_ (word₃-frobenius-x (suc n) (suc n) (suc n))
      (word₃-frobenius-x (suc (suc n)) n n))

cubic-ordered-source : ℕ → C² .fst
cubic-ordered-source n = cubic-source n Two.+ rotation-source n (suc (suc n))

-- The order used by the Adams-Wang algebraic endpoint is also checked
-- at chain level: h_(n+1)^3 + h_n^2 h_(n+2), without commuting words.
cubic-ordered-boundary : (n : ℕ)
  → d₂ (cubic-ordered-source n)
    ≡ word₃ (h (suc n)) (h (suc n)) (h (suc n))
      Three.+ word₃ (h n) (h n) (h (suc (suc n)))
cubic-ordered-boundary n =
  IsGroupHom.pres· (d₂Hom .snd) (cubic-source n) (rotation-source n (suc (suc n)))
  ∙ cong₂ Three._+_ (cubic-boundary-as-words n) (rotation-boundary n (suc (suc n)))
  ∙ F³.cancel-middle-pair
      (word₃ (h (suc n)) (h (suc n)) (h (suc n)))
      (word₃ (h (suc (suc n))) (h n) (h n))
      (word₃ (h n) (h n) (h (suc (suc n))))
