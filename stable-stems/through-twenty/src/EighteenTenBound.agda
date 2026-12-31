{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTenBound where

-- The two last Hopf readings in this descent cost sixteen and
-- four. Only the μ direction can contribute to the last kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; invEquiv; compEquiv)
open import Cubical.Data.Fin using (factorEquiv)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound using (isPropBound)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StableStems.Range using (module Stem)
open import OddSphereFiniteness using (module Odd)
open import PeriodCharts using (both; along; period)
open import RelativeMultiple using (Killed)
open import FiniteKernelLift using (Family)
open import BinaryFlagChart using (Bit)
open import BinaryBounds using (Upper; Image)
open import BinaryDescent using (module Step)
open import EighthClassification using (eighth-stem)
open import TenLetterComparison using (James; Agreement; extension)
open import EighteenBinaryBounds
open import EighteenTenFibre using (E₁₀; P; module On)
import EighteenTenLine as Line
import EighteenElevenMono as Mono
import SeventeenTen
import SeventeenElevenMono

E₁₁ = Eleven.E
module R₁₀ = Step (c 10) (c 11) E₁₀ using (detect; extend)
D = Stem.G 8 11
private
  e = compEquiv (invEquiv (factorEquiv {2} {2})) (fst (eighth-stem 11))
  family : Family 4 (fst D)
  family = fst e , λ {i} {j} p → sym (retEq e i) ∙ cong (invEq e) p ∙ retEq e j

abstract
  two : Killed 2 D
  two = along 2 (eighth-stem 11) (both {Bit} {Bit} 2 (period 1 1) (period 1 1))

  onto : isSurjective H₁₂
  onto x = Eleven.exact-P x (SeventeenElevenMono.zero x)

  image₁₁ : Image 64 (c 11) E₁₁
  image₁₁ = R₁₁.detect H₁₂ Eleven.suspends onto bounded₁₂ 15 64 4 twelve
    LowerSeventh.family LowerSeventh.member

  eleven : Upper {A 11} 64 (c 11)
  eleven = R₁₁.inject Mono.injective 64 image₁₁

module Given (h : James) (a : Agreement h) where
  module J = On h a
  abstract
    image : Image 16 (c 10) E₁₀
    image = R₁₀.detect J.H₁₁ J.annihilate (J.onto-H SeventeenTen.zero) (Odd.bounded 4 17)
      3 16 1 eleven family (λ i → two _)

    bound : Upper {A 10} 32 (c 10)
    bound = R₁₀.extend 16 2 (fst P) image (J.lift Line.two) Line.small

abstract
  upper : Upper {A 10} 32 (c 10)
  upper r = T.rec (isPropBound 32 _) (λ { (h , p) → Given.bound h p r }) extension
