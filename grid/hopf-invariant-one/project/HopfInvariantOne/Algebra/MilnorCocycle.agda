{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorCocycle where

-- Actual degree-four cocycles in the full countable Milnor polynomial
-- model.  The proof works for arbitrary four Frobenius powers of ξ₁;
-- its degree-49 specialization is [ξ₁|ξ₁^16|ξ₁^16|ξ₁^16].

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as P
open import Cubical.Tactics.CommRingSolver
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as MP

data SlotImage (S : Type₀) : Type₀ where
  singleSlot : S → SlotImage S
  splitSlot : S → S → SlotImage S

mapSlotImage : {S T : Type₀} → (S → T) → SlotImage S → SlotImage T
mapSlotImage f (singleSlot s) = singleSlot (f s)
mapSlotImage f (splitSlot l r) = splitSlot (f l) (f r)

-- The first Fin is the chosen coproduct position; the second is the
-- position of the original generator.  Recursive shifts preserve order.
placement : {n : ℕ} → F.Fin n → F.Fin n → SlotImage (F.Fin (suc n))
placement F.zero F.zero = splitSlot F.zero F.one
placement F.zero (F.suc s) = singleSlot (F.suc (F.suc s))
placement (F.suc p) F.zero = singleSlot F.zero
placement (F.suc p) (F.suc s) = mapSlotImage F.suc (placement p s)

module SlotInterpretation (S : Type₀) where
  module T = MP.Slots S
  open CommRingStr (MP.TensorRing S .snd)
  open Exponentiation (MP.TensorRing S)

  interpretImage : SlotImage S → ℕ → MP.TensorRing S .fst
  interpretImage (singleSlot s) = T.ξ s
  interpretImage (splitSlot l r) = T.deltaGenerator l r

  unit-value : (i : SlotImage S) → interpretImage i zero ≡ 1r
  unit-value (singleSlot s) = refl
  unit-value (splitSlot l r) = T.delta-zero l r

  delta-ξ₁ : (l r : S) → T.deltaGenerator l r 1 ≡ T.ξ l 1 + T.ξ r 1
  delta-ξ₁ l r = cong₂ _+_
    (·IdR (T.ξ l 1 · 1r) ∙ ·IdR (T.ξ l 1))
    (cong (_· T.ξ r 1) (1ⁿ≡1 2) ∙ ·IdL (T.ξ r 1))

module Coface {n : ℕ} (p : F.Fin n) where
  module I = SlotInterpretation (F.Fin (suc n))
  module E = MP.SlotEvaluation (MP.TensorRing (F.Fin (suc n)))
    (P.constPolynomial BoolCR (F.Fin (suc n) × ℕ)) (F.Fin n)
    (λ s → I.interpretImage (placement p s))
    (λ s → I.unit-value (placement p s))
  open E public

coface : {n : ℕ} → F.Fin n
  → CommRingHom (MP.TensorRing (F.Fin n)) (MP.TensorRing (F.Fin (suc n)))
coface p = Coface.hom p

-- The preceding degree-three insertion maps are precisely these generic
-- cofaces at arity three, so the two consecutive differentials use the
-- same full Milnor coproduct.
coface₃₁ : (p : MP.C³ .fst) → coface F.zero .fst p ≡ MP.insert MP.split₁ .fst p
coface₃₁ = CP.hom-agreement (coface F.zero) (MP.insert MP.split₁)
  (λ _ → refl)
  (λ { (F.zero , n) → refl ; (F.one , n) → refl ; (F.two , n) → refl })

coface₃₂ : (p : MP.C³ .fst) → coface F.one .fst p ≡ MP.insert MP.split₂ .fst p
coface₃₂ = CP.hom-agreement (coface F.one) (MP.insert MP.split₂)
  (λ _ → refl)
  (λ { (F.zero , n) → refl ; (F.one , n) → refl ; (F.two , n) → refl })

coface₃₃ : (p : MP.C³ .fst) → coface F.two .fst p ≡ MP.insert MP.split₃ .fst p
coface₃₃ = CP.hom-agreement (coface F.two) (MP.insert MP.split₃)
  (λ _ → refl)
  (λ { (F.zero , n) → refl ; (F.one , n) → refl ; (F.two , n) → refl })

C⁵ : CommRing ℓ-zero
C⁵ = MP.TensorRing (F.Fin 5)

module Four = MP.Slots (F.Fin 4)
module Five = MP.Slots (F.Fin 5)
module R⁴ = CommRingStr (MP.C⁴ .snd)
module R⁵ = CommRingStr (C⁵ .snd)
module F⁴ = CF.CharacteristicTwo MP.C⁴ (CP.two-zero (F.Fin 4 × ℕ))
module F⁵ = CF.CharacteristicTwo C⁵ (CP.two-zero (F.Fin 5 × ℕ))

outerLeft₄ outerRight₄ : CommRingHom MP.C⁴ C⁵
outerLeft₄ = MP.renameSlots F.suc
outerRight₄ = MP.renameSlots F.weakenFin

boundary₄ : MP.C⁴ .fst → C⁵ .fst
boundary₄ p = outerLeft₄ .fst p + coface F.zero .fst p
  + coface F.one .fst p + coface F.two .fst p
  + coface F.three .fst p + outerRight₄ .fst p
  where open CommRingStr (C⁵ .snd)

quadruple : {ℓ : Level} (R : CommRing ℓ) → R .fst → R .fst → R .fst → R .fst → R .fst
quadruple R a b c d = ((a · b) · c) · d
  where open CommRingStr (R .snd)

frobeniusWord : ℕ → ℕ → ℕ → ℕ → MP.C⁴ .fst
frobeniusWord a b c d = quadruple MP.C⁴
  (F⁴.frobenius a (Four.ξ F.zero 1))
  (F⁴.frobenius b (Four.ξ F.one 1))
  (F⁴.frobenius c (Four.ξ F.two 1))
  (F⁴.frobenius d (Four.ξ F.three 1))

-- The target generator in each slot is primitive after any iterated
-- Frobenius.  This uses characteristic two and the actual Δξ₁ formula.
imageFrobenius : SlotImage (F.Fin 5) → ℕ → C⁵ .fst
imageFrobenius (singleSlot s) n = F⁵.frobenius n (Five.ξ s 1)
imageFrobenius (splitSlot l r) n =
  F⁵.frobenius n (Five.ξ l 1) R⁵.+ F⁵.frobenius n (Five.ξ r 1)

interpreted-frobenius : (i : SlotImage (F.Fin 5)) (n : ℕ)
  → F⁵.frobenius n (SlotInterpretation.interpretImage (F.Fin 5) i 1)
    ≡ imageFrobenius i n
interpreted-frobenius (singleSlot s) n = refl
interpreted-frobenius (splitSlot l r) n =
  cong (F⁵.frobenius n) (SlotInterpretation.delta-ξ₁ (F.Fin 5) l r)
  ∙ F⁵.frobenius-additive n (Five.ξ l 1) (Five.ξ r 1)

coface-frobenius : (p s : F.Fin 4) (n : ℕ)
  → coface p .fst (F⁴.frobenius n (Four.ξ s 1))
    ≡ imageFrobenius (placement p s) n
coface-frobenius p s n = CF.HomPowers.preserves-frobenius (coface p) n (Four.ξ s 1)
  ∙ cong (F⁵.frobenius n) (Coface.ξ-image p s 1)
  ∙ interpreted-frobenius (placement p s) n

renaming-frobenius : (ren : F.Fin 4 → F.Fin 5) (s : F.Fin 4) (n : ℕ)
  → MP.renameSlots ren .fst (F⁴.frobenius n (Four.ξ s 1))
    ≡ F⁵.frobenius n (Five.ξ (ren s) 1)
renaming-frobenius ren s n =
  CF.HomPowers.preserves-frobenius (MP.renameSlots ren) n (Four.ξ s 1)

quadruple-image : {ℓ ℓ' : Level} {R : CommRing ℓ} {S : CommRing ℓ'}
  (f : CommRingHom R S) (a b c d : R .fst)
  → f .fst (quadruple R a b c d)
    ≡ quadruple S (f .fst a) (f .fst b) (f .fst c) (f .fst d)
quadruple-image {R = R} {S = S} f a b c d = h.pres· ((a A.· b) A.· c) d
  ∙ cong (B._· (f .fst d))
    (h.pres· (a A.· b) c ∙ cong (B._· (f .fst c)) (h.pres· a b))
  where
  module A = CommRingStr (R .snd)
  module B = CommRingStr (S .snd)
  module h = IsCommRingHom (f .snd)

coface-word-image : (p : F.Fin 4) (a b c d : ℕ)
  → coface p .fst (frobeniusWord a b c d)
    ≡ quadruple C⁵ (imageFrobenius (placement p F.zero) a)
        (imageFrobenius (placement p F.one) b)
        (imageFrobenius (placement p F.two) c)
        (imageFrobenius (placement p F.three) d)
coface-word-image p a b c d = quadruple-image (coface p)
  (F⁴.frobenius a (Four.ξ F.zero 1))
  (F⁴.frobenius b (Four.ξ F.one 1))
  (F⁴.frobenius c (Four.ξ F.two 1))
  (F⁴.frobenius d (Four.ξ F.three 1))
  ∙ (λ i → quadruple C⁵ (coface-frobenius p F.zero a i)
      (coface-frobenius p F.one b i) (coface-frobenius p F.two c i)
      (coface-frobenius p F.three d i))

renaming-word-image : (ren : F.Fin 4 → F.Fin 5) (a b c d : ℕ)
  → MP.renameSlots ren .fst (frobeniusWord a b c d)
    ≡ quadruple C⁵ (F⁵.frobenius a (Five.ξ (ren F.zero) 1))
        (F⁵.frobenius b (Five.ξ (ren F.one) 1))
        (F⁵.frobenius c (Five.ξ (ren F.two) 1))
        (F⁵.frobenius d (Five.ξ (ren F.three) 1))
renaming-word-image ren a b c d = quadruple-image (MP.renameSlots ren)
  (F⁴.frobenius a (Four.ξ F.zero 1))
  (F⁴.frobenius b (Four.ξ F.one 1))
  (F⁴.frobenius c (Four.ξ F.two 1))
  (F⁴.frobenius d (Four.ξ F.three 1))
  ∙ (λ i → quadruple C⁵ (renaming-frobenius ren F.zero a i)
      (renaming-frobenius ren F.one b i) (renaming-frobenius ren F.two c i)
      (renaming-frobenius ren F.three d i))

module PrimitiveWordCancellation {ℓ : Level} (R : CommRing ℓ)
  (two-zero : CommRingStr._+_ (R .snd)
      (CommRingStr.1r (R .snd)) (CommRingStr.1r (R .snd))
        ≡ CommRingStr.0r (R .snd)) where
  open CommRingStr (R .snd)
  module C = CF.CharacteristicTwo R two-zero
  q = quadruple R

  -- Expanding the four primitive coproducts leaves each of the five
  -- possible unit-slot insertions exactly twice, hence zero over F₂.
  telescope-zero : (a₁ a₂ b₂ b₃ c₃ c₄ d₄ d₅ : R .fst)
    → q a₂ b₃ c₄ d₅ + q (a₁ + a₂) b₃ c₄ d₅
      + q a₁ (b₂ + b₃) c₄ d₅ + q a₁ b₂ (c₃ + c₄) d₅
      + q a₁ b₂ c₃ (d₄ + d₅) + q a₁ b₂ c₃ d₄ ≡ 0r
  telescope-zero a₁ a₂ b₂ b₃ c₃ c₄ d₄ d₅ = rearrange ∙ C.double-zero duplicated
    where
    duplicated = q a₂ b₃ c₄ d₅ + q a₁ b₃ c₄ d₅ + q a₁ b₂ c₄ d₅
      + q a₁ b₂ c₃ d₅ + q a₁ b₂ c₃ d₄
    rearrange : q a₂ b₃ c₄ d₅ + q (a₁ + a₂) b₃ c₄ d₅
      + q a₁ (b₂ + b₃) c₄ d₅ + q a₁ b₂ (c₃ + c₄) d₅
      + q a₁ b₂ c₃ (d₄ + d₅) + q a₁ b₂ c₃ d₄ ≡ duplicated + duplicated
    rearrange = solve! R

frobeniusWord-cocycle : (a b c d : ℕ)
  → boundary₄ (frobeniusWord a b c d) ≡ R⁵.0r
frobeniusWord-cocycle a b c d =
  (λ i → renaming-word-image F.suc a b c d i
    R⁵.+ coface-word-image F.zero a b c d i
    R⁵.+ coface-word-image F.one a b c d i
    R⁵.+ coface-word-image F.two a b c d i
    R⁵.+ coface-word-image F.three a b c d i
    R⁵.+ renaming-word-image F.weakenFin a b c d i)
  ∙ PrimitiveWordCancellation.telescope-zero C⁵ (CP.two-zero (F.Fin 5 × ℕ))
      (F⁵.frobenius a (Five.ξ F.zero 1)) (F⁵.frobenius a (Five.ξ F.one 1))
      (F⁵.frobenius b (Five.ξ F.one 1)) (F⁵.frobenius b (Five.ξ F.two 1))
      (F⁵.frobenius c (Five.ξ F.two 1)) (F⁵.frobenius c (Five.ξ F.three 1))
      (F⁵.frobenius d (Five.ξ F.three 1)) (F⁵.frobenius d (Five.ξ F.four 1))

powerWord : ℕ → ℕ → ℕ → ℕ → MP.C⁴ .fst
powerWord a b c d = quadruple MP.C⁴
  (Four.ξ F.zero 1 ^ a) (Four.ξ F.one 1 ^ b)
  (Four.ξ F.two 1 ^ c) (Four.ξ F.three 1 ^ d)
  where open Exponentiation MP.C⁴

frobeniusWord-as-powers : (a b c d : ℕ)
  → frobeniusWord a b c d
    ≡ powerWord (CF.twoPower a) (CF.twoPower b) (CF.twoPower c) (CF.twoPower d)
frobeniusWord-as-powers a b c d i = quadruple MP.C⁴
  (F⁴.frobenius-is-power a (Four.ξ F.zero 1) i)
  (F⁴.frobenius-is-power b (Four.ξ F.one 1) i)
  (F⁴.frobenius-is-power c (Four.ξ F.two 1) i)
  (F⁴.frobenius-is-power d (Four.ξ F.three 1) i)

powerWord-cocycle : (a b c d : ℕ)
  → boundary₄ (powerWord (CF.twoPower a) (CF.twoPower b) (CF.twoPower c) (CF.twoPower d))
    ≡ R⁵.0r
powerWord-cocycle a b c d = sym (cong boundary₄ (frobeniusWord-as-powers a b c d))
  ∙ frobeniusWord-cocycle a b c d

target : MP.C⁴ .fst
target = powerWord 1 16 16 16

target-is-cocycle : boundary₄ target ≡ R⁵.0r
target-is-cocycle = powerWord-cocycle 0 4 4 4

module TargetProjection {ℓ} (R : CommRing ℓ)
  (coefficients : CommRingHom BoolCR R) (X₁ X₂ X₃ X₄ : R .fst) where
  open Exponentiation R
  module E⁴ = Exponentiation MP.C⁴
  module Q = MP.ProjectedInsertions R coefficients X₁ X₂ X₃ X₄

  factor-image : (s : F.Fin 4) (n : ℕ)
    → Q.Q.projection .fst (Four.ξ s 1 E⁴.^ n) ≡ Q.axes s ^ n
  factor-image s n = MP.RingMap.power-image Q.Q.projection (Four.ξ s 1) n
    ∙ cong (_^ n) (Q.Q.ξ-image s 1)

  powerWord-image : (a b c d : ℕ)
    → Q.Q.projection .fst (powerWord a b c d)
      ≡ quadruple R (X₁ ^ a) (X₂ ^ b) (X₃ ^ c) (X₄ ^ d)
  powerWord-image a b c d = quadruple-image Q.Q.projection
    (Four.ξ F.zero 1 E⁴.^ a) (Four.ξ F.one 1 E⁴.^ b)
    (Four.ξ F.two 1 E⁴.^ c) (Four.ξ F.three 1 E⁴.^ d)
    ∙ (λ i → quadruple R (factor-image F.zero a i) (factor-image F.one b i)
        (factor-image F.two c i) (factor-image F.three d i))

  target-image : Q.Q.projection .fst target
    ≡ quadruple R (X₁ ^ 1) (X₂ ^ 16) (X₃ ^ 16) (X₄ ^ 16)
  target-image = powerWord-image 1 16 16 16
