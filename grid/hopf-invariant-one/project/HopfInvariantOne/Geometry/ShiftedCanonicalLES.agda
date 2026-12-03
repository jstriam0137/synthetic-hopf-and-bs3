{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedCanonicalLES where

-- The canonical loop-to-fiber boundary, expressed in the actual adjacent
-- homotopy degrees through the pinned loop-shift equivalence.  Its
-- exactness and its agreement with the cofiber-compatible relative d1
-- are proved here, with no implicit identification of boundary choices.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopShiftNaturality using (loop-shift-natural-point)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
import HopfInvariantOne.Geometry.CanonicalLoopLES as Canonical
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Duality
import HopfInvariantOne.Comparison.Homology as H

private
  variable
    ℓ : Level

inverse-loop-shift-natural : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B)
  (x : πAb (suc n) A .fst)
  → invEq (homotopy-loop-shift-one n B .fst) (πAbMap (suc n) f .fst x)
    ≡ πAbMap n (Ω→ f) .fst (invEq (homotopy-loop-shift-one n A .fst) x)
inverse-loop-shift-natural {A = A} {B = B} n f x =
  cong (invEq (eB .fst))
    (sym (cong (πAbMap (suc n) f .fst) (secEq (eA .fst) x))
      ∙ sym (loop-shift-natural-point n f y))
  ∙ retEq (eB .fst) _
  where
  eA = homotopy-loop-shift-one n A
  eB = homotopy-loop-shift-one n B
  y = invEq (eA .fst) x

module Sequence {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ) where
  module L = Canonical.Sequence f n
  module L⁺ = Canonical.Sequence f (suc n)

  boundary : AbGroupHom (πAb (suc n) B) (πAb n (fiber∙ f))
  boundary = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (homotopy-loop-shift-one n B))) L.boundary

  projection-boundary-zero : (x : πAb (suc n) B .fst)
    → L.projection .fst (boundary .fst x) ≡ AbGroupStr.0g (πAb n A .snd)
  projection-boundary-zero x = L.projection-boundary-zero (invEq (homotopy-loop-shift-one n B .fst) x)

  boundary-forward-zero : (x : πAb (suc n) A .fst)
    → boundary .fst (L⁺.forward .fst x) ≡ AbGroupStr.0g (πAb n (fiber∙ f) .snd)
  boundary-forward-zero x = cong (L.boundary .fst) (inverse-loop-shift-natural n f x)
    ∙ L.boundary-loop-forward-zero (invEq (homotopy-loop-shift-one n A .fst) x)

  kernel-boundary : (x : πAb (suc n) B .fst) → isInKer boundary x → isInIm L⁺.forward x
  kernel-boundary x killed = PT.map
    (λ { (y , equal) → homotopy-loop-shift-one n A .fst .fst y ,
      sym (loop-shift-natural-point n f y)
      ∙ cong (homotopy-loop-shift-one n B .fst .fst) equal
      ∙ secEq (homotopy-loop-shift-one n B .fst) x })
    (L.kernel-boundary (invEq (homotopy-loop-shift-one n B .fst) x) killed)

relative-first-as-boundary-projection : {A B C : Pointed₀}
  (f : A →∙ B) (g : B →∙ C) (n : ℕ) (x : πAb (suc n) (fiber∙ g) .fst)
  → Duality.Duality.relative-first-differential f g n .fst x
    ≡ Sequence.boundary f n .fst (πAbMap (suc n) (Fiber.projection g) .fst x)
relative-first-as-boundary-projection f g n x =
  πAbMap-compose-point n (Fiber.boundary f) (Ω→ (Fiber.projection g))
    (invEq (homotopy-loop-shift-one n (fiber∙ g) .fst) x)
  ∙ cong (πAbMap n (Fiber.boundary f) .fst)
    (sym (inverse-loop-shift-natural n (Fiber.projection g) x))

projection-first-zero : {A B C : Pointed₀}
  (f : A →∙ B) (g : B →∙ C) (n : ℕ) (x : πAb (suc n) (fiber∙ g) .fst)
  → πAbMap n (Fiber.projection f) .fst (Duality.Duality.relative-first-differential f g n .fst x)
    ≡ AbGroupStr.0g (πAb n A .snd)
projection-first-zero f g n x =
  cong (πAbMap n (Fiber.projection f) .fst) (relative-first-as-boundary-projection f g n x)
  ∙ Sequence.projection-boundary-zero f n (πAbMap (suc n) (Fiber.projection g) .fst x)

module RelativeComplex {A B C D : Pointed₀}
  (f : A →∙ B) (g : B →∙ C) (h : C →∙ D) (n : ℕ) where
  module First = Duality.Duality g h
  module Next = Duality.Duality f g

  square-zero : (x : πAb (2 + n) (fiber∙ h) .fst)
    → Next.relative-first-differential n .fst (First.relative-first-differential (suc n) .fst x)
      ≡ AbGroupStr.0g (πAb n (fiber∙ f) .snd)
  square-zero x = relative-first-as-boundary-projection f g n (First.relative-first-differential (suc n) .fst x)
    ∙ cong (Sequence.boundary f n .fst) (projection-first-zero g h (suc n) x)
    ∙ IsGroupHom.pres1 (Sequence.boundary f n .snd)

  complex : H.ShortComplex ℓ-zero
  H.ShortComplex.Incoming complex = πAb (2 + n) (fiber∙ h)
  H.ShortComplex.Middle complex = πAb (suc n) (fiber∙ g)
  H.ShortComplex.Outgoing complex = πAb n (fiber∙ f)
  H.ShortComplex.incoming complex = First.relative-first-differential (suc n)
  H.ShortComplex.outgoing complex = Next.relative-first-differential n
  H.ShortComplex.square-zero complex = square-zero
