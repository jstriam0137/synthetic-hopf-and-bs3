{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenUpperAscent where

-- A lower bound at S¹¹ forces all three attaching columns to
-- attain their maximal sizes. No enumeration of an even sphere
-- is needed to compare two lifts from S¹³.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import StableStems.Range using (module Stem)
open import MarkedSixth using (sixth-stem)
open import MarkedSeventh using (seventh-stem)
open import EighthClassification using (eighth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import OddSphereFiniteness using (module Odd)
open import BoundedSuspension using (Bounded)
open import PeriodCharts using (both; along; period)
open import RelativeMultiple using (Killed)
open import FiniteKernelLift using (chart)
open import BinaryFlagChart using (Bit)
open import BinaryAscent using (Lower; through)
open import BinaryBounds using (Upper)
open import BinaryDescent using (module Step)
open import BinarySaturation using (Size; module At)
open import NineteenUpperSizes as B hiding (period)
open import NineteenElevenColumn
import NineteenMiddleColumns as Rim
import BinaryExpansion
import BinaryKernelBound
import BinaryFullKernel as Full
import BinaryReach
import CyclicKernelMultiple as Period
import FiniteKernelComparison

private
  module K₁₂ = BinaryKernelBound.At (c 12) E₁₂ using (bound; via)
  module K₁₃ = BinaryKernelBound.At (c 13) E₁₃ using (bound)
  module R₁₁ = Step (c 11) (c 12) E₁₁ using (detect; inject)
  module Compare = FiniteKernelComparison.Along P₁₃ E₁₃ X.Current.killed
    (X.Current.preimage (5 , refl) (4 , refl)) 240 (fst (seventh-stem 16))
    (isFinSet→Discrete (Odd.finite 5 18)) using (compare)
  family = chart 2 2 (fst (eighth-stem 11))

abstract
  two : Killed 2 (Stem.G 8 11)
  two = along 2 (eighth-stem 11) (both {Bit} {Bit} 2 (period 1 1) (period 1 1))

  bounded₁₂ : Bounded (A 12)
  bounded₁₂ = T.map (λ { (n , h) → _ ,
    Period.extension E₁₁ H₁₂ Eleven.exact (suc n) 2 h two }) (Odd.bounded 4 18)

  eleven : Upper {A 11} 64 (c 11)
  eleven = R₁₁.inject injective 64 (R₁₁.detect H₁₂ Eleven.suspends onto bounded₁₂
    3 64 1 twelve family (λ i → two _))

private
  module U₁₂ = BinaryExpansion.Across (c 11) (c 12) E₁₁ H₁₂ Eleven.suspends onto bounded₁₂
    4 1 family (λ _ → two _) using (embed)

module From (low : Lower {A 11} 64 (c 11)) where
  abstract
    twelve-low : Lower {A 12} 256 (c 12)
    twelve-low = U₁₂.embed 64 injective (isFinSet→Discrete (Odd.finite 4 18)) low

    thirteen-low : Lower {A 13} 64 (c 13)
    thirteen-low = K₁₂.via (c 13) 4 64 (K₁₂.bound 4 (fst P₁₂)
      (λ _ x _ → Y.Current.preimage (3 , refl) (2 , refl) x)
      (source-bound (fst P₁₂) small)) (isFinSet→Discrete (Odd.finite 5 18)) twelve-low

    fourteen-low : Lower {A 14} 64 (c 14)
    fourteen-low = through (c 13) (c 14) E₁₃ H₁₄ Thirteen.suspends 2 32 2
      (K₁₃.bound 2 (fst axis) (λ _ x _ → line x) (source-bound (fst axis) (fin-bound 2)))
      (λ _ x y → Compare.compare (fst x) (fst y)) thirteen-low Sixth.family
      (λ i → BinaryReach.lift (c 14) H₁₄ 1 _ (Sixth.member i) (Rim.hopf _) bounded₁₄)

  private
    module V₁₂ = Full.At (c 12) E₁₂ 63 4 twelve-low (R₁₂.via 64 thirteen) using (monic)
    module V₁₃ = Full.At (c 13) E₁₃ 31 2 thirteen-low image₁₃ using (monic)
    module V₁₄ = Full.At (c 14) E₁₄ 31 2 fourteen-low (R₁₄.via 32 fifteen) using (monic)

  abstract
    twelve-mono : isInjective P₁₂
    twelve-mono = V₁₂.monic P₁₂ small (λ _ x _ → Y.Current.preimage (3 , refl) (2 , refl) x)

    thirteen-mono : isInjective axis
    thirteen-mono = V₁₃.monic axis (fin-bound 2) (λ _ x _ → line x)

    fourteen-mono : isInjective P₁₄
    fourteen-mono = V₁₄.monic P₁₄ (Chart.bound 1 (Stem.G 6 19) (sixth-stem 19))
      (λ _ x _ → Fourteen.Current.preimage (7 , refl) (6 , refl) x)

    eleven-size : Size 64 (A 11)
    eleven-size = At.size (c 11) 64 eleven low

    twelve-size : Size 256 (A 12)
    twelve-size = At.size (c 12) 256 twelve twelve-low

    thirteen-size : Size 64 (A 13)
    thirteen-size = At.size (c 13) 64 thirteen thirteen-low

    fourteen-size : Size 64 (A 14)
    fourteen-size = At.size (c 14) 64 fourteen fourteen-low
