{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenEightAscent where

-- The two comparison kernels are controlled differently. At S⁸ the
-- James map is faithful on 2-power torsion. At S⁹ we compare images
-- by deciding membership in the finite Whitehead column.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (_^_)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemThree.FiniteFamilyBound using (source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import OddSphereFiniteness using (module Odd)
open import ThreeByThree using (send)
open import BinaryFlagChart using (Triple)
open import BinaryAscent using (Lower; through)
open import EighteenEightBound using (A₇; A₈; A₉; c₇; c₈; c₉; E₈; module P; module U₈; finite)
open import EighteenNineBound as Nine using (D; B; d; E₉)
import EighteenEightBound as Eight
import BinaryKernelBound
import FiniteKernelComparison
import EightLetterComparison as L
import NineLetterFibre as J
import NineClassification
import NineKernel
import TenthComplete

private
  module K₈ = BinaryKernelBound.At c₈ E₈ using (BoundAt; compare; via)
  module K₉ = BinaryKernelBound.At c₉ E₉ using (bound)
  module Q = FiniteKernelComparison.Along Nine.P E₉ (NineKernel.James.Degree.killed 7 25)
    Nine.kernel 6 (fst (TenthComplete.stable 5)) (isFinSet→Discrete (Odd.finite 3 17)) using (compare)

  module FromEight (h : L.James) (p : L.Agreement h) where
    open Eight.On h p using (module M; module B; edge)
    abstract
      bound : K₈.BoundAt 8
      bound = K₈.compare M.i (M.Count.monic finite) 8 edge
        (λ r x t z → B.binary (π'-comm 26 {A = S₊∙ 17}) M.d r _
          (send {n = 2 ^ r} M.i x t) (M.previous x z))
        (source-bound edge (fin-bound 8))

  module FromNine (h : J.James) (p : J.Agreement h) (e : GroupEquiv Triple D) where
    module V = Nine.With h p using (module Given; module J; H)
    module R = V.Given e using (family; lifts)
    abstract
      ten : Lower {A₉} 16 c₉ → Lower {B} 32 d
      ten low = through c₉ d E₉ V.H V.J.Top.annihilate 2 8 4
        (K₉.bound 2 (fst Nine.P) (λ _ x _ → Nine.kernel x) Nine.column)
        (λ _ x y → Q.compare (fst x) (fst y)) low R.family R.lifts

module From (low : Lower {A₇} 16 c₇) where
  abstract
    eight : Lower {A₈} 128 c₈
    eight = P.lower 8 16 3 (isFinSet→Discrete (Odd.finite 2 17)) low U₈.family U₈.member

    nine : Lower {A₉} 16 c₉
    nine = T.rec T.squash₁ (λ { (h , p) →
      K₈.via c₉ 8 16 (FromEight.bound h p) (isFinSet→Discrete (Odd.finite 3 17)) eight }) L.extension

    ten : Lower {B} 32 d
    ten = T.rec2 T.squash₁ (λ { (h , p) e → FromNine.ten h p e nine }) J.extension
      (NineClassification.classified 8)
