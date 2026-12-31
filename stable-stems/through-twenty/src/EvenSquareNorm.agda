{-# OPTIONS --safe --cubical --guardedness #-}
module EvenSquareNorm where

-- Detect the obstruction for ten simultaneous swaps by the
-- half-turn of the two reflected coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Foundations.Pointed using (Pointed₀; pt)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import CubicalCellSphere using (Cell)
import LoopTranspose
import DoubleTranspose
import FourSwaps
import CancelTurns as D
open D using (_⊕_)

Zero : {Z : Type₀} (T : Z → Z) (x : Z)
  (d : T (T x) ≡ x) → Type₀
Zero T x d = Σ[ p ∈ T x ≡ x ] (cong T p ⊕ p ≡ d)

module Last (X : Pointed₀) where
  module A = LoopTranspose.At (Ω (Ω X))
  module B = DoubleTranspose.At X
  Z = A.D
  turn : Z → Z
  turn z i j k l = z (~ i) (~ j) k l

  private
    s t u : Z → Z
    s z i j k l = z k l i j
    t z i j k l = z i k j l
    u z = t (A.normalize (s (A.normalize z)))

    section : (z : Z) → u (s (t z)) ≡ z
    section z = cong t (A.unchanged (s (A.normalize (s (t z))))
      ⊕ cong s (A.unchanged (s (t z))))

    reflect : (z : Z) → u (B.pair z) ≡ turn (u z)
    reflect z = refl

    transfer : (z : Z) → Zero B.pair z refl → Zero turn (u z) refl
    transfer z (p , q) = cong u p ,
      (sym (D.distribute u (cong B.pair p) p) ⊕ cong (cong u) q)

  abstract
    detect : Σ[ z ∈ Z ] (Zero turn z refl → ⊥) →
      Σ[ z ∈ Z ] (Zero B.pair z refl → ⊥)
    detect (z , d) = s (t z) , λ q → d (subst (λ y → Zero turn y refl) (section z)
      (transfer (s (t z)) q))

module At (X : Pointed₀) where
  Z = Cell 19 (pt X)
  module F = Last ((Ω^ 16) X)
  private
    module A = FourSwaps.Cases.Swap₁₀ X using (T; descend; join)
    module B = FourSwaps.Cases.Swap₆ ((Ω^ 8) X) using (T; descend; join)

    weave separate : Z → Z
    weave z r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 r7 s7 r8 s8 r9 s9 r10 s10 = z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    separate z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 = z r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 r7 s7 r8 s8 r9 s9 r10 s10

  swap : Z → Z
  swap z r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 = z s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10

  private
    convert : (z : Z) → Zero swap (separate z) refl → Zero A.T z refl
    convert z (p , q) = cong weave p ,
      (sym (D.distribute weave (cong swap p) p) ⊕ cong (cong weave) q)

    first : (z : Z) → Zero A.T z refl → Zero B.T z refl
    first z (p , q) = sym (A.join z) ⊕ p , (sym (A.descend z p) ⊕ q)

    second : (z : Z) → Zero B.T z refl → Zero F.B.pair z refl
    second z (p , q) = sym (B.join z) ⊕ p , (sym (B.descend z p) ⊕ q)

    path : (z : Z) → A.T z ≡ z
    path z = A.join z ⊕ B.join z ⊕ (λ s → F.B.relative i0 (inS z) s)

  abstract
    connected : (z : Z) → swap z ≡ z
    connected z = cong separate (path (weave z))

    detect : Σ[ z ∈ Z ] (Zero F.turn z refl → ⊥) →
      Σ[ z ∈ Z ] (Zero swap z refl → ⊥)
    detect h with F.detect h
    ... | z , d = separate z , λ p → d (second z (first z (convert z p)))
