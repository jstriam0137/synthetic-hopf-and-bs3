{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenRimLift where

-- The parity of every integral Hopf value on S¹⁶ vanishes,
-- as the Whitehead square of S¹⁵ is nonzero. Composing with η
-- therefore lands in the suspension image from S¹⁵.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms
open import StableStems.ClassicalLow using (first; first-at-one)
import IndexedSuspension as Map
import HopfEtaComparison
open import LowProducts using (η)
open import TenSquareEta using (module Hopf)
open import WhiteheadReadout using (module TwoCases)
import BinaryKernelComparison as Compare
import SixteenEtaNotDouble as Test
import SuspendedParity
import SquareOrder
import JamesInvariant
import HopfKernel.Brunerie as W
open ST using (∣_∣₂)

module N = JamesInvariant.With 13 27 (13 , refl) (12 , refl) (η 25) (12 , refl) (11 , refl)
  using (natural)
private module A = JamesInvariant.James 13 27 (13 , refl) (12 , refl)
module B = JamesInvariant.James 13 28 (12 , refl) (11 , refl)
private
  module R = SuspendedParity.At 27 (W.Critical.w 13) (SquareOrder.OddSquare.On.twice 12 98 refl)
    (η 25) (first 26) (first-at-one 26)
Live = W.Critical.square 13 ≡ 1π' 29 → Empty.⊥
g = ∣ Test.B.g ∣₂

private
  module Cases = TwoCases (first 26) using (cases)
  i = ∣ idfun∙ (S₊∙ 29) ∣₂

  abstract
    cases : (y : fst B.Z) → (y ≡ 1π' 30) ⊎ (y ≡ fst R.h i)
    cases y = Sum.map (λ z → z) (λ p → p ∙ first-at-one 26
      ∙ cong ∣_∣₂ (sym (∘∙-idʳ (η 26)))) (Cases.cases y)

abstract
  align : η 28 ≡ Hopf.eta 29
  align = Map.same 31 30 (η 28) (Hopf.eta 29) (HopfEtaComparison.same 28)

module At (live : Live) where
  private
    abstract
      nonzero : isInKer A.P i → Empty.⊥
      nonzero p = live (sym (cong ∣_∣₂ (∘∙-idˡ (W.Critical.w 13))) ∙ p)
    module V = Compare.At R.h A.P i cases nonzero R.even using (reverse)

  abstract
    zero : (x : fst A.Y) → isInKer B.H (ST.map (_∘∙ η 28) x)
    zero x = N.natural x ∙ V.reverse _ (A.killed x)

    lift : isInIm B.E g
    lift = B.exact g (cong (fst B.H) (sym (cong ∣_∣₂ (cong (Test.w ∘∙_) align))) ∙ zero ∣ Test.w ∣₂)
