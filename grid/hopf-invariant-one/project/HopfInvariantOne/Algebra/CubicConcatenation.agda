{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.CubicConcatenation where

-- Concatenation in the concrete polynomial cobar model in degrees 1,2,3.
-- This is different from polynomial multiplication within a fixed C^n.
-- The Leibniz identity below is proved from the actual coface maps.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Tactics.CommRingSolver
open import HopfInvariantOne.Algebra.CubicFrobenius
open import HopfInvariantOne.Algebra.CubicPolynomial

first middle last : CommRingHom C¹ C³
first = face₂ ∘cr right₁
middle = face₀ ∘cr right₁
last = face₀ ∘cr left₁

word₂ : C¹ .fst → C¹ .fst → C² .fst
word₂ a b = right₁ .fst a Two.· left₁ .fst b

word₃ : C¹ .fst → C¹ .fst → C¹ .fst → C³ .fst
word₃ a b c = first .fst a Three.· middle .fst b Three.· last .fst c

concat₂₁ : C² .fst → C¹ .fst → C³ .fst
concat₂₁ a b = face₃ .fst a Three.· last .fst b

concat₁₂ : C¹ .fst → C² .fst → C³ .fst
concat₁₂ a b = first .fst a Three.· face₀ .fst b

concat₂₁-additive : (a b : C² .fst) (c : C¹ .fst)
  → concat₂₁ (a Two.+ b) c ≡ concat₂₁ a c Three.+ concat₂₁ b c
concat₂₁-additive a b c = Three.·DistL+ (face₃ .fst a) (face₃ .fst b) (last .fst c)

concat₁₂-additive : (a : C¹ .fst) (b c : C² .fst)
  → concat₁₂ a (b Two.+ c) ≡ concat₁₂ a b Three.+ concat₁₂ a c
concat₁₂-additive a b c = Three.·DistR+ (first .fst a) (face₀ .fst b) (face₀ .fst c)

concat₂₁-word₂ : (a b c : C¹ .fst) → concat₂₁ (word₂ a b) c ≡ word₃ a b c
concat₂₁-word₂ a b c = cong (Three._· last .fst c)
  (cong₂ Three._·_ (face₃-right a) (face₃-left b))

concat₁₂-word₂ : (a b c : C¹ .fst) → concat₁₂ a (word₂ b c) ≡ word₃ a b c
concat₁₂-word₂ a b c = Three.·Assoc (first .fst a) (middle .fst b) (last .fst c)

concatenation-Leibniz : (a b : C¹ .fst)
  → d₂ (word₂ a b) ≡ concat₂₁ (d₁ a) b Three.+ concat₁₂ a (d₁ b)
concatenation-Leibniz a b = left-normalize ∙ sym cancellation ∙ sym right-normalize
  where
  open Three
  A = middle .fst a
  B = middle .fst b
  C = first .fst a
  D = face₁ .fst (right₁ .fst a)
  E = face₀ .fst (delta .fst b)
  F = last .fst b

  left-normalize : d₂ (word₂ a b) ≡ A · F + D · F + C · E + C · B
  left-normalize i = A · F + D · face₁-left b i
    + C · face₂-left b i + face₃-right a i · face₃-left b i

  right-normalize : concat₂₁ (d₁ a) b + concat₁₂ a (d₁ b)
    ≡ (A + D + C) · F + C · (F + E + B)
  right-normalize i =
    (face₃-left a i + face₃-delta a i + face₃-right a i) · F
    + C · (F + E + B)

  cancellation : (A + D + C) · F + C · (F + E + B)
    ≡ A · F + D · F + C · E + C · B
  cancellation = rearrange A B C D E F
    ∙ cong ((A · F + D · F + C · E + C · B) +_) (F³.double-zero (C · F))
    ∙ +IdR (A · F + D · F + C · E + C · B)
    where
    rearrange : (u v w z s t : C³ .fst)
      → (u + z + w) · t + w · (t + s + v)
        ≡ (u · t + z · t + w · s + w · v) + (w · t + w · t)
    rearrange u v w z s t = solve! C³

d₂-with-right-cocycle : (a b : C¹ .fst) → d₁ b ≡ Two.0r
  → d₂ (word₂ a b) ≡ concat₂₁ (d₁ a) b
d₂-with-right-cocycle a b db = concatenation-Leibniz a b
  ∙ cong (Three._+_ (concat₂₁ (d₁ a) b))
      (cong (concat₁₂ a) db
       ∙ cong (Three._·_ (first .fst a)) (IsCommRingHom.pres0 (face₀ .snd))
       ∙ RingTheory.0RightAnnihilates (CommRing→Ring C³) (first .fst a))
  ∙ Three.+IdR _

d₂-with-left-cocycle : (a b : C¹ .fst) → d₁ a ≡ Two.0r
  → d₂ (word₂ a b) ≡ concat₁₂ a (d₁ b)
d₂-with-left-cocycle a b da = concatenation-Leibniz a b
  ∙ cong (Three._+ (concat₁₂ a (d₁ b)))
      (cong (λ z → concat₂₁ z b) da
       ∙ cong (Three._· last .fst b) (IsCommRingHom.pres0 (face₃ .snd))
       ∙ RingTheory.0LeftAnnihilates (CommRing→Ring C³) (last .fst b))
  ∙ Three.+IdL _

word₂-frobenius-x : (i j : ℕ)
  → word₂ (F¹.frobenius i One.x) (F¹.frobenius j One.x)
    ≡ F².frobenius i Two.x₁ Two.· F².frobenius j Two.x₂
word₂-frobenius-x i j = cong₂ Two._·_
  (HomPowers.preserves-frobenius right₁ i One.x)
  (HomPowers.preserves-frobenius left₁ j One.x)

word₃-frobenius-x : (i j k : ℕ)
  → word₃ (F¹.frobenius i One.x) (F¹.frobenius j One.x) (F¹.frobenius k One.x)
    ≡ F³.frobenius i Three.x₁ Three.· F³.frobenius j Three.x₂ Three.· F³.frobenius k Three.x₃
word₃-frobenius-x i j k l =
  HomPowers.preserves-frobenius first i One.x l
    Three.· HomPowers.preserves-frobenius middle j One.x l
    Three.· HomPowers.preserves-frobenius last k One.x l
