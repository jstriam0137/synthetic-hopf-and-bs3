{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49PolynomialBasis where

-- The separating functional on the standard polynomial HIT, evaluated on
-- products and finite sums. These identities connect symbolic polynomial
-- expansions with the finite Boolean certificate.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (⊕-comm)
import Cubical.Data.FinData as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Ring.BigOps
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Support
open import HopfInvariantOne.Algebra.Cobar49Vectors using (Word4; word)
open import HopfInvariantOne.Algebra.Cobar49Polynomial
open import HopfInvariantOne.Algebra.BinomialParity

open P
open Exponentiation PolynomialRing
open RingTheory (CommRing→Ring PolynomialRing)
module PS = Sum (CommRing→Ring PolynomialRing)
module CS = InCharacteristicTwo PolynomialRing polynomial-characteristic-two

coefficient-and : (a b : Bool)
  → CS.coefficient (a and b) ≡ CS.coefficient a · CS.coefficient b
coefficient-and false b = sym (0LeftAnnihilates (CS.coefficient b))
coefficient-and true b = sym (·IdL (CS.coefficient b))

coefficientHom : CommRingHom BoolCR PolynomialRing
coefficientHom = CS.coefficient , makeIsCommRingHom refl CS.coefficient-xor coefficient-and

X₁ X₂ X₃ X₄ : Polynomial
X₁ = monomial (word 1 0 0 0)
X₂ = monomial (word 0 1 0 0)
X₃ = monomial (word 0 0 1 0)
X₄ = monomial (word 0 0 0 1)

X₁-power : (a : ℕ) → X₁ ^ a ≡ monomial (word a 0 0 0)
X₁-power zero = refl
X₁-power (suc a) = cong (X₁ ·_) (X₁-power a)

X₂-power : (b : ℕ) → X₂ ^ b ≡ monomial (word 0 b 0 0)
X₂-power zero = refl
X₂-power (suc b) = cong (X₂ ·_) (X₂-power b)

X₃-power : (c : ℕ) → X₃ ^ c ≡ monomial (word 0 0 c 0)
X₃-power zero = refl
X₃-power (suc c) = cong (X₃ ·_) (X₃-power c)

X₄-power : (d : ℕ) → X₄ ^ d ≡ monomial (word 0 0 0 d)
X₄-power zero = refl
X₄-power (suc d) = cong (X₄ ·_) (X₄-power d)

first-two-powers : (a b : ℕ)
  → (X₁ ^ a) · (X₂ ^ b) ≡ monomial (word a b 0 0)
first-two-powers a b = cong₂ _·_ (X₁-power a) (X₂-power b)
  ∙ cong (λ n → monomial (word n b 0 0)) (Nat.+-zero a)

first-three-powers : (a b c : ℕ)
  → ((X₁ ^ a) · (X₂ ^ b)) · (X₃ ^ c) ≡ monomial (word a b c 0)
first-three-powers a b c = cong₂ _·_ (first-two-powers a b) (X₃-power c)
  ∙ (λ i → monomial (word (Nat.+-zero a i) (Nat.+-zero b i) c 0))

four-powers : (a b c d : ℕ)
  → (((X₁ ^ a) · (X₂ ^ b)) · (X₃ ^ c)) · (X₄ ^ d)
    ≡ monomial (word a b c d)
four-powers a b c d = cong₂ _·_ (first-three-powers a b c) (X₄-power d)
  ∙ (λ i → monomial (word (Nat.+-zero a i) (Nat.+-zero b i)
                          (Nat.+-zero c i) d))

evaluate-four-powers : (a b c d : ℕ)
  → evaluate ((((X₁ ^ a) · (X₂ ^ b)) · (X₃ ^ c)) · (X₄ ^ d))
    ≡ support a b c d
evaluate-four-powers a b c d = cong evaluate (four-powers a b c d)

evaluate-coefficient : (b : Bool) (x : Polynomial)
  → evaluate (CS.coefficient b · x) ≡ b and evaluate x
evaluate-coefficient false x = cong evaluate (0LeftAnnihilates x)
evaluate-coefficient true x = cong evaluate (·IdL x)

evaluate-sum : {n : ℕ} (f : F.FinVec Polynomial n)
  → evaluate (PS.∑ f) ≡ Sum.∑ (CommRing→Ring BoolCR) (λ i → evaluate (f i))
evaluate-sum {zero} f = refl
evaluate-sum {suc n} f = cong (evaluate (f F.zero) ⊕_)
  (evaluate-sum (λ i → f (F.suc i)))

module BS = Sum (CommRing→Ring BoolCR)

finite-parity : (n : ℕ) (f : ℕ → Bool)
  → BS.∑ {n = n} (λ i → f (F.toℕ i)) ≡ parityBelow n f
finite-parity zero f = refl
finite-parity (suc n) f = BS.∑Last {n = n} (λ i → f (F.toℕ i))
  ∙ cong₂ _⊕_
      (BS.∑Ext {n = n} (λ i → cong f (F.weakenRespToℕ i))
       ∙ finite-parity n f)
      (cong f (F.toFromId n))
  ∙ ⊕-comm (parityBelow n f) (f n)

evaluate-natural-sum : (n : ℕ) (f : ℕ → Polynomial)
  → evaluate (PS.∑ {n = n} (λ i → f (F.toℕ i)))
    ≡ parityBelow n (λ i → evaluate (f i))
evaluate-natural-sum n f = evaluate-sum {n = n} (λ i → f (F.toℕ i))
  ∙ finite-parity n (λ i → evaluate (f i))
