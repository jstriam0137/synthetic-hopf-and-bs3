{-# OPTIONS --safe --cubical --guardedness #-}
module EighteenSwapNorm where

-- Detect the obstruction for eighteen simultaneous swaps by the
-- half-turn of the two reflected coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; pt)
open import CubicalCellSphere using (Cell)
import CancelTurns as D

open import Cubical.Data.Empty using (⊥)
open import Cubical.Homotopy.Loopspace using (Ω^_)

import FourSwaps
open D using (_⊕_)

open import EvenSquareNorm using (Zero; module Last)

module At (X : Pointed₀) where
  Z = Cell 35 (pt X)
  module F = Last ((Ω^ 32) X) using (module B; detect; turn)
  private
    module A = FourSwaps.Cases.Swap₁₈ X using (T; descend; join)
    module B = FourSwaps.Cases.Swap₁₄ ((Ω^ 8) X) using (T; descend; join)
    module C = FourSwaps.Cases.Swap₁₀ ((Ω^ 16) X) using (T; descend; join)
    module E = FourSwaps.Cases.Swap₆ ((Ω^ 24) X) using (T; descend; join)

    weave separate : Z → Z
    weave z r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 r7 s7 r8 s8 r9 s9 r10 s10 r11 s11 r12 s12 r13 s13 r14 s14 r15 s15 r16 s16 r17 s17 r18 s18 = z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18
    separate z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 = z r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 r7 s7 r8 s8 r9 s9 r10 s10 r11 s11 r12 s12 r13 s13 r14 s14 r15 s15 r16 s16 r17 s17 r18 s18

  swap : Z → Z
  swap z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 = z s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18

  private
    convert : (z : Z) → Zero swap (separate z) refl → Zero A.T z refl
    convert z (p , q) = cong weave p ,
      (sym (D.distribute weave (cong swap p) p) ⊕ cong (cong weave) q)

    first : (z : Z) → Zero A.T z refl → Zero B.T z refl
    first z (p , q) = sym (A.join z) ⊕ p , (sym (A.descend z p) ⊕ q)

    second : (z : Z) → Zero B.T z refl → Zero C.T z refl
    second z (p , q) = sym (B.join z) ⊕ p , (sym (B.descend z p) ⊕ q)

    third : (z : Z) → Zero C.T z refl → Zero E.T z refl
    third z (p , q) = sym (C.join z) ⊕ p , (sym (C.descend z p) ⊕ q)

    fourth : (z : Z) → Zero E.T z refl → Zero F.B.pair z refl
    fourth z (p , q) = sym (E.join z) ⊕ p , (sym (E.descend z p) ⊕ q)

    path : (z : Z) → A.T z ≡ z
    path z = A.join z ⊕ B.join z ⊕ C.join z ⊕ E.join z ⊕ (λ s → F.B.relative i0 (inS z) s)

  abstract
    connected : (z : Z) → swap z ≡ z
    connected z = cong separate (path (weave z))

    detect : Σ[ z ∈ Z ] (Zero F.turn z refl → ⊥) →
      Σ[ z ∈ Z ] (Zero swap z refl → ⊥)
    detect h with F.detect h
    ... | z , d = separate z , λ p → d (fourth z (third z (second z (first z (convert z p)))))
