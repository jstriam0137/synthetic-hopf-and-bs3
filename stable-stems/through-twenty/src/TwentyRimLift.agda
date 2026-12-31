{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRimLift where

-- The parity of every integral Hopf value on S²⁰ vanishes,
-- as the Whitehead square of S¹⁹ is nonzero. Composing with η
-- therefore lands in the suspension image from S¹⁹.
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
import TwentyEtaNotDouble as Test
import SuspendedParity
import SquareOrder
import JamesInvariant
import HopfKernel.Brunerie as W
open ST using (∣_∣₂)

private
  module N = JamesInvariant.With 17 35 (17 , refl) (16 , refl) (η 33) (16 , refl) (15 , refl)
  module A = JamesInvariant.James 17 35 (17 , refl) (16 , refl)
module B = JamesInvariant.James 17 36 (16 , refl) (15 , refl)
module R = SuspendedParity.At 35 (W.Critical.w 17) (SquareOrder.OddSquare.On.twice 16 162 refl)
  (η 33) (first 34) (first-at-one 34) using (even; h)
Live = W.Critical.square 17 ≡ 1π' 37 → Empty.⊥
g = ∣ Test.B.g ∣₂

private
  module Cases = TwoCases (first 34) using (cases)
  i = ∣ idfun∙ (S₊∙ 37) ∣₂

  abstract
    cases : (y : fst B.Z) → (y ≡ 1π' 38) ⊎ (y ≡ fst R.h i)
    cases y = Sum.map (λ z → z) (λ p → p ∙ first-at-one 34
      ∙ cong ∣_∣₂ (sym (∘∙-idʳ (η 34)))) (Cases.cases y)

abstract
  align : η 36 ≡ Hopf.eta 37
  align = Map.same 39 38 (η 36) (Hopf.eta 37) (HopfEtaComparison.same 36)

module At (live : Live) where
  private
    abstract
      nonzero : isInKer A.P i → Empty.⊥
      nonzero p = live (sym (cong ∣_∣₂ (∘∙-idˡ (W.Critical.w 17))) ∙ p)
    module V = Compare.At R.h A.P i cases nonzero R.even using (reverse)

  abstract
    zero : (x : fst A.Y) → isInKer B.H (ST.map (_∘∙ η 36) x)
    zero x = N.natural x ∙ V.reverse _ (A.killed x)

    lift : isInIm B.E g
    lift = B.exact g (cong (fst B.H) (sym (cong ∣_∣₂ (cong (Test.w ∘∙_) align))) ∙ zero ∣ Test.w ∣₂)
