{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorCubicRelations where

-- The checked two-generator polynomial cobar identities embed into
-- the actual full countable Milnor cochain algebra. Every inclusion,
-- coface comparison, representative, and ordered product is explicit.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (false; true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicConcatenation as CC
import HopfInvariantOne.Algebra.CubicBoundary as CB
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat

module One = M.Slots (F.Fin 1)
module Two = M.Slots (F.Fin 2)
module Three = M.Slots (F.Fin 3)

include₁ : CommRingHom CP.C¹ (Full.C 1)
include₁ = CP.substitution λ { CP.X → One.ξ F.zero 1 ; CP.Y → One.ξ F.zero 2 }

include₂ : CommRingHom CP.C² (Full.C 2)
include₂ = CP.substitution λ
  { CP.X₁ → Two.ξ F.zero 1 ; CP.Y₁ → Two.ξ F.zero 2
  ; CP.X₂ → Two.ξ F.one 1 ; CP.Y₂ → Two.ξ F.one 2 }

include₃ : CommRingHom CP.C³ (Full.C 3)
include₃ = CP.substitution λ
  { CP.X₁ → Three.ξ F.zero 1 ; CP.Y₁ → Three.ξ F.zero 2
  ; CP.X₂ → Three.ξ F.one 1 ; CP.Y₂ → Three.ξ F.one 2
  ; CP.X₃ → Three.ξ F.two 1 ; CP.Y₃ → Three.ξ F.two 2 }

module GeneratorFormulas (S : Type₀) where
  open CommRingStr (M.TensorRing S .snd)
  open Exponentiation (M.TensorRing S)
  module Slot = M.Slots S

  delta-ξ₂ : (l r : S)
    → Slot.deltaGenerator l r 2
      ≡ (Slot.ξ l 2 + (Slot.ξ l 1 · Slot.ξ l 1) · Slot.ξ r 1) + Slot.ξ r 2
  delta-ξ₂ l r = cong₂ _+_
    (·IdR (Slot.ξ l 2 · 1r) ∙ ·IdR (Slot.ξ l 2))
    (cong₂ _+_
      (cong (_· Slot.ξ r 1) (cong (Slot.ξ l 1 ·_) (·IdR (Slot.ξ l 1))))
      (cong (_· Slot.ξ r 2) (1ⁿ≡1 4) ∙ ·IdL (Slot.ξ r 2)))
    ∙ +Assoc (Slot.ξ l 2) ((Slot.ξ l 1 · Slot.ξ l 1) · Slot.ξ r 1) (Slot.ξ r 2)

oldFace₁ : F.Fin 3 → CommRingHom CP.C¹ CP.C²
oldFace₁ F.zero = CP.left₁
oldFace₁ F.one = CP.delta
oldFace₁ F.two = CP.right₁

oldFace₂ : F.Fin 4 → CommRingHom CP.C² CP.C³
oldFace₂ F.zero = CP.face₀
oldFace₂ F.one = CP.face₁
oldFace₂ F.two = CP.face₂
oldFace₂ F.three = CP.face₃

face₁-generators : (i : F.Fin 3) (v : CP.Variables₁)
  → Full.face 1 i .fst (include₁ .fst (CP.Polynomial.var v))
    ≡ include₂ .fst (oldFace₁ i .fst (CP.Polynomial.var v))
face₁-generators F.zero CP.X = refl
face₁-generators F.zero CP.Y = refl
face₁-generators F.one CP.X = MC.SlotInterpretation.delta-ξ₁ (F.Fin 2) F.zero F.one
face₁-generators F.one CP.Y = GeneratorFormulas.delta-ξ₂ (F.Fin 2) F.zero F.one
face₁-generators F.two CP.X = refl
face₁-generators F.two CP.Y = refl

face₂-generators : (i : F.Fin 4) (v : CP.Variables₂)
  → Full.face 2 i .fst (include₂ .fst (CP.Polynomial.var v))
    ≡ include₃ .fst (oldFace₂ i .fst (CP.Polynomial.var v))
face₂-generators F.zero CP.X₁ = refl
face₂-generators F.zero CP.Y₁ = refl
face₂-generators F.zero CP.X₂ = refl
face₂-generators F.zero CP.Y₂ = refl
face₂-generators F.one CP.X₁ = MC.SlotInterpretation.delta-ξ₁ (F.Fin 3) F.zero F.one
face₂-generators F.one CP.Y₁ = GeneratorFormulas.delta-ξ₂ (F.Fin 3) F.zero F.one
face₂-generators F.one CP.X₂ = refl
face₂-generators F.one CP.Y₂ = refl
face₂-generators F.two CP.X₁ = refl
face₂-generators F.two CP.Y₁ = refl
face₂-generators F.two CP.X₂ = MC.SlotInterpretation.delta-ξ₁ (F.Fin 3) F.one F.two
face₂-generators F.two CP.Y₂ = GeneratorFormulas.delta-ξ₂ (F.Fin 3) F.one F.two
face₂-generators F.three CP.X₁ = refl
face₂-generators F.three CP.Y₁ = refl
face₂-generators F.three CP.X₂ = refl
face₂-generators F.three CP.Y₂ = refl

face₁-image : (i : F.Fin 3) (p : CP.C¹ .fst)
  → Full.face 1 i .fst (include₁ .fst p) ≡ include₂ .fst (oldFace₁ i .fst p)
face₁-image i = CP.hom-agreement (Full.face 1 i ∘cr include₁) (include₂ ∘cr oldFace₁ i)
  (λ { false → IsCommRingHom.pres0 ((Full.face 1 i ∘cr include₁) .snd)
      ∙ sym (IsCommRingHom.pres0 ((include₂ ∘cr oldFace₁ i) .snd))
     ; true → IsCommRingHom.pres1 ((Full.face 1 i ∘cr include₁) .snd)
      ∙ sym (IsCommRingHom.pres1 ((include₂ ∘cr oldFace₁ i) .snd)) })
  (face₁-generators i)

face₂-image : (i : F.Fin 4) (p : CP.C² .fst)
  → Full.face 2 i .fst (include₂ .fst p) ≡ include₃ .fst (oldFace₂ i .fst p)
face₂-image i = CP.hom-agreement (Full.face 2 i ∘cr include₂) (include₃ ∘cr oldFace₂ i)
  (λ { false → IsCommRingHom.pres0 ((Full.face 2 i ∘cr include₂) .snd)
      ∙ sym (IsCommRingHom.pres0 ((include₃ ∘cr oldFace₂ i) .snd))
     ; true → IsCommRingHom.pres1 ((Full.face 2 i ∘cr include₂) .snd)
      ∙ sym (IsCommRingHom.pres1 ((include₃ ∘cr oldFace₂ i) .snd)) })
  (face₂-generators i)

module Parenthesization {ℓ} (R : CommRing ℓ) where
  open CommRingStr (R .snd)

  three : (a b c : R .fst) → a + (b + (c + 0r)) ≡ (a + b) + c
  three a b c = cong (λ z → a + (b + z)) (+IdR c) ∙ +Assoc a b c

  four : (a b c d : R .fst) → a + (b + (c + (d + 0r))) ≡ ((a + b) + c) + d
  four a b c d = cong (a +_) (three b c d) ∙ +Assoc a (b + c) d
    ∙ cong (_+ d) (+Assoc a b c)

d₁-image : (p : CP.C¹ .fst) → Full.d 1 .fst (include₁ .fst p) ≡ include₂ .fst (CP.d₁ p)
d₁-image p = Parenthesization.three (Full.C 2)
    (Full.face 1 F.zero .fst (include₁ .fst p))
    (Full.face 1 F.one .fst (include₁ .fst p))
    (Full.face 1 F.two .fst (include₁ .fst p))
  ∙ cong₂ _+_ (cong₂ _+_ (face₁-image F.zero p) (face₁-image F.one p)) (face₁-image F.two p)
  ∙ sym (IsCommRingHom.pres+ (include₂ .snd) (CP.left₁ .fst p CP.Two.+ CP.delta .fst p)
      (CP.right₁ .fst p)
    ∙ cong (_+ include₂ .fst (CP.right₁ .fst p))
        (IsCommRingHom.pres+ (include₂ .snd) (CP.left₁ .fst p) (CP.delta .fst p)))
  where open CommRingStr (Full.C 2 .snd)

d₂-image : (p : CP.C² .fst) → Full.d 2 .fst (include₂ .fst p) ≡ include₃ .fst (CP.d₂ p)
d₂-image p = Parenthesization.four (Full.C 3)
    (Full.face 2 F.zero .fst (include₂ .fst p))
    (Full.face 2 F.one .fst (include₂ .fst p))
    (Full.face 2 F.two .fst (include₂ .fst p))
    (Full.face 2 F.three .fst (include₂ .fst p))
  ∙ cong₂ _+_ (cong₂ _+_ (cong₂ _+_ (face₂-image F.zero p) (face₂-image F.one p))
      (face₂-image F.two p)) (face₂-image F.three p)
  ∙ sym (IsCommRingHom.pres+ (include₃ .snd)
      ((CP.face₀ .fst p CP.Three.+ CP.face₁ .fst p) CP.Three.+ CP.face₂ .fst p) (CP.face₃ .fst p)
    ∙ cong (_+ include₃ .fst (CP.face₃ .fst p))
      (IsCommRingHom.pres+ (include₃ .snd) (CP.face₀ .fst p CP.Three.+ CP.face₁ .fst p) (CP.face₂ .fst p)
       ∙ cong (_+ include₃ .fst (CP.face₂ .fst p))
          (IsCommRingHom.pres+ (include₃ .snd) (CP.face₀ .fst p) (CP.face₁ .fst p))))
  where open CommRingStr (Full.C 3 .snd)

word₂ : Full.C 1 .fst → Full.C 1 .fst → Full.C 2 .fst
word₂ = Concat.concatenate 1 1

word₃ : Full.C 1 .fst → Full.C 1 .fst → Full.C 1 .fst → Full.C 3 .fst
word₃ a b c = Concat.concatenate 2 1 (word₂ a b) c

include-right₁ : (a : CP.C¹ .fst)
  → include₂ .fst (CP.right₁ .fst a) ≡ Concat.leftHom 1 1 .fst (include₁ .fst a)
include-right₁ = CP.hom-agreement (include₂ ∘cr CP.right₁) (Concat.leftHom 1 1 ∘cr include₁)
  (λ _ → refl) (λ { CP.X → refl ; CP.Y → refl })

include-left₁ : (a : CP.C¹ .fst)
  → include₂ .fst (CP.left₁ .fst a) ≡ Concat.rightHom 1 1 .fst (include₁ .fst a)
include-left₁ = CP.hom-agreement (include₂ ∘cr CP.left₁) (Concat.rightHom 1 1 ∘cr include₁)
  (λ _ → refl) (λ { CP.X → refl ; CP.Y → refl })

include-word₂ : (a b : CP.C¹ .fst)
  → include₂ .fst (CC.word₂ a b) ≡ word₂ (include₁ .fst a) (include₁ .fst b)
include-word₂ a b = IsCommRingHom.pres· (include₂ .snd) (CP.right₁ .fst a) (CP.left₁ .fst b)
  ∙ cong₂ (CommRingStr._·_ (Full.C 2 .snd)) (include-right₁ a) (include-left₁ b)

include-first : (a : CP.C¹ .fst)
  → include₃ .fst (CC.first .fst a)
    ≡ Concat.leftHom 2 1 .fst (Concat.leftHom 1 1 .fst (include₁ .fst a))
include-first = CP.hom-agreement (include₃ ∘cr CC.first)
  (Concat.leftHom 2 1 ∘cr (Concat.leftHom 1 1 ∘cr include₁))
  (λ _ → refl) (λ { CP.X → refl ; CP.Y → refl })

include-middle : (a : CP.C¹ .fst)
  → include₃ .fst (CC.middle .fst a)
    ≡ Concat.leftHom 2 1 .fst (Concat.rightHom 1 1 .fst (include₁ .fst a))
include-middle = CP.hom-agreement (include₃ ∘cr CC.middle)
  (Concat.leftHom 2 1 ∘cr (Concat.rightHom 1 1 ∘cr include₁))
  (λ _ → refl) (λ { CP.X → refl ; CP.Y → refl })

include-last : (a : CP.C¹ .fst)
  → include₃ .fst (CC.last .fst a) ≡ Concat.rightHom 2 1 .fst (include₁ .fst a)
include-last = CP.hom-agreement (include₃ ∘cr CC.last) (Concat.rightHom 2 1 ∘cr include₁)
  (λ _ → refl) (λ { CP.X → refl ; CP.Y → refl })

include-word₃ : (a b c : CP.C¹ .fst)
  → include₃ .fst (CC.word₃ a b c)
    ≡ word₃ (include₁ .fst a) (include₁ .fst b) (include₁ .fst c)
include-word₃ a b c = IsCommRingHom.pres· (include₃ .snd)
    (CC.first .fst a CP.Three.· CC.middle .fst b) (CC.last .fst c)
  ∙ cong₂ _·_
      (IsCommRingHom.pres· (include₃ .snd) (CC.first .fst a) (CC.middle .fst b)
       ∙ cong₂ _·_ (include-first a) (include-middle b)) (include-last c)
  ∙ cong (_· Concat.rightHom 2 1 .fst (include₁ .fst c))
      (sym (IsCommRingHom.pres· (Concat.leftHom 2 1 .snd)
        (Concat.leftHom 1 1 .fst (include₁ .fst a)) (Concat.rightHom 1 1 .fst (include₁ .fst b))))
  where open CommRingStr (Full.C 3 .snd)

h : ℕ → Full.C 1 .fst
h n = include₁ .fst (CB.h n)

h-explicit : (n : ℕ) → h n ≡ CF.Powers.frobenius (Full.C 1) n (One.ξ F.zero 1)
h-explicit n = CF.HomPowers.preserves-frobenius include₁ n CP.One.x

h-is-cocycle : (n : ℕ) → Full.d 1 .fst (h n) ≡ CommRingStr.0r (Full.C 2 .snd)
h-is-cocycle n = d₁-image (CB.h n)
  ∙ cong (include₂ .fst) (CB.h-is-cocycle n) ∙ IsCommRingHom.pres0 (include₂ .snd)

adjacent-source : ℕ → Full.C 1 .fst
adjacent-source n = include₁ .fst (CP.F¹.frobenius n CP.One.y)

adjacent-source-explicit : (n : ℕ)
  → adjacent-source n ≡ CF.Powers.frobenius (Full.C 1) n (One.ξ F.zero 2)
adjacent-source-explicit n = CF.HomPowers.preserves-frobenius include₁ n CP.One.y

adjacent-boundary : (n : ℕ) → Full.d 1 .fst (adjacent-source n) ≡ word₂ (h (suc n)) (h n)
adjacent-boundary n = d₁-image (CP.F¹.frobenius n CP.One.y)
  ∙ cong (include₂ .fst) (CB.adjacent-boundary n ∙ sym (CC.word₂-frobenius-x (suc n) n))
  ∙ include-word₂ (CB.h (suc n)) (CB.h n)

commutation-source : ℕ → ℕ → Full.C 1 .fst
commutation-source i j = include₁ .fst (CB.commutation-source i j)

commutation-source-explicit : (i j : ℕ)
  → commutation-source i j ≡ CommRingStr._·_ (Full.C 1 .snd) (h i) (h j)
commutation-source-explicit i j = IsCommRingHom.pres· (include₁ .snd) (CB.h i) (CB.h j)

primitive-commutation-boundary : (i j : ℕ)
  → Full.d 1 .fst (commutation-source i j)
    ≡ CommRingStr._+_ (Full.C 2 .snd) (word₂ (h i) (h j)) (word₂ (h j) (h i))
primitive-commutation-boundary i j = d₁-image (CB.commutation-source i j)
  ∙ cong (include₂ .fst) (CB.primitive-commutation-as-words i j)
  ∙ IsCommRingHom.pres+ (include₂ .snd) (CC.word₂ (CB.h i) (CB.h j)) (CC.word₂ (CB.h j) (CB.h i))
  ∙ cong₂ (CommRingStr._+_ (Full.C 2 .snd))
      (include-word₂ (CB.h i) (CB.h j)) (include-word₂ (CB.h j) (CB.h i))

cubic-source : ℕ → Full.C 2 .fst
cubic-source n = include₂ .fst (CB.cubic-source n)

cubic-boundary : (n : ℕ)
  → Full.d 2 .fst (cubic-source n)
    ≡ CommRingStr._+_ (Full.C 3 .snd)
        (word₃ (h (suc n)) (h (suc n)) (h (suc n)))
        (word₃ (h (suc (suc n))) (h n) (h n))
cubic-boundary n = d₂-image (CB.cubic-source n)
  ∙ cong (include₃ .fst) (CB.cubic-boundary-as-words n)
  ∙ IsCommRingHom.pres+ (include₃ .snd)
      (CC.word₃ (CB.h (suc n)) (CB.h (suc n)) (CB.h (suc n)))
      (CC.word₃ (CB.h (suc (suc n))) (CB.h n) (CB.h n))
  ∙ cong₂ (CommRingStr._+_ (Full.C 3 .snd))
      (include-word₃ (CB.h (suc n)) (CB.h (suc n)) (CB.h (suc n)))
      (include-word₃ (CB.h (suc (suc n))) (CB.h n) (CB.h n))

cubic-ordered-source : ℕ → Full.C 2 .fst
cubic-ordered-source n = include₂ .fst (CB.cubic-ordered-source n)

-- The second word has the requested low-low-high order. Its rotation
-- correction remains in the explicit source; no words are commuted.
cubic-ordered-boundary : (n : ℕ)
  → Full.d 2 .fst (cubic-ordered-source n)
    ≡ CommRingStr._+_ (Full.C 3 .snd)
        (word₃ (h (suc n)) (h (suc n)) (h (suc n)))
        (word₃ (h n) (h n) (h (suc (suc n))))
cubic-ordered-boundary n = d₂-image (CB.cubic-ordered-source n)
  ∙ cong (include₃ .fst) (CB.cubic-ordered-boundary n)
  ∙ IsCommRingHom.pres+ (include₃ .snd)
      (CC.word₃ (CB.h (suc n)) (CB.h (suc n)) (CB.h (suc n)))
      (CC.word₃ (CB.h n) (CB.h n) (CB.h (suc (suc n))))
  ∙ cong₂ (CommRingStr._+_ (Full.C 3 .snd))
      (include-word₃ (CB.h (suc n)) (CB.h (suc n)) (CB.h (suc n)))
      (include-word₃ (CB.h n) (CB.h n) (CB.h (suc (suc n))))
