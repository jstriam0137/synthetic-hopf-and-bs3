{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyNineTransfer where

-- The incoming group is the zero twelfth stem. The preceding
-- Whitehead column vanishes, so the James invariant realizes the
-- whole eleventh stem in π₃₀(S¹⁰).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Nat using (suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (isPropBound)
open import BoundedSuspension using (Bounded)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper; Image)
open import BinaryDescent using (module Step)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import OddSphereFiniteness using (module Odd)
open import NineLetterFibre using (James; Agreement; extension; module L)
open import TwentyRimTransfer using (A; c)
import NineLetterFibre
import BinaryExpansion
import CyclicKernelMultiple
import AdjointWhiteheadImage
import CyclicPrimaryLine as Line
import NineteenNineBoundary
import StableTripleSuspension
import TwelfthStable

module J = AdjointWhiteheadImage.At 7
E₉ = suspMapπ'Hom {A = S₊∙ 9} 28
module R = Step (c 9) (c 10) E₉ using (detect; inject)
module Eleven = Line.With 6 62 503 (All.eleven complete 6) refl using (family; member)

module On (h : James) (a : Agreement h) where
  open NineLetterFibre.On h a using (module G; j; module RangeOf)
  private
    lo : _ ≃ _
    lo = fst (G.A→B 16) , RangeOf.comparison 15 16 refl
    abstract
      low : isSurjective (G.A→B 16)
      low y = T.∣ invEq lo y , secEq lo y ∣₁

  module U = J.On h j (λ _ → refl) low
  module Before = U.Degree 26 (StableTripleSuspension.At.onto 11 3) using (onto-H)
  module Exact = L.Degree h j (λ _ → refl) 28 (RangeOf.comparison 27 4 refl)
  H₁₀ = L.H h 28
  open L.With h j (λ _ → refl) 28 public using (annihilate)

  abstract
    onto : isSurjective H₁₀
    onto = Before.onto-H NineteenNineBoundary.vanishes

    bounded : Bounded (A 10)
    bounded = T.map (λ { (n , t) → _ ,
      CyclicKernelMultiple.extension E₉ H₁₀ Exact.exact (suc n) 504 t
        (Chart.period 503 _ (All.eleven complete 6)) }) (Odd.bounded 3 19)

    image : Upper {A 10} 64 (c 10) → Image 8 (c 9) E₉
    image b = R.detect H₁₀ annihilate onto bounded 7 8 3 b Eleven.family Eleven.member

  module Hopf = BinaryExpansion.Across (c 9) (c 10) E₉ H₁₀ annihilate onto bounded
    8 3 Eleven.family Eleven.member

abstract
  injective : isInjective E₉
  injective x t = T.rec (ST.squash₂ _ _) (λ { (h , p) →
    On.Exact.injective h p (TwelfthStable.stable 5) x t }) extension

  bounded : Bounded (A 10)
  bounded = T.rec T.squash₁ (λ { (h , p) → On.bounded h p }) extension

  nine : Upper {A 10} 64 (c 10) → Upper {A 9} 8 (c 9)
  nine b r = T.rec (isPropBound _ _) (λ { (h , p) → R.inject injective 8 (On.image h p b) r }) extension

  ten-low : Lower {A 9} 8 (c 9) → Lower {A 10} 64 (c 10)
  ten-low b = T.rec T.squash₁ (λ { (h , p) →
    On.Hopf.embed h p 8 injective (isFinSet→Discrete (Odd.finite 3 19)) b }) extension
