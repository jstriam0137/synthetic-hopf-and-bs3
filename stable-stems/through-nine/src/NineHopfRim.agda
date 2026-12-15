{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineHopfRim where

-- The two adjacent degrees of the attaching map of J₂(S⁸).
-- In degree 16 its nonzero image makes the next suspension onto.
-- In degree 17 its source bounds the new kernel.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound; image-via)
import StemSeven.LowerRims as Rims
import StemSeven.OddKernel as Rim
import EightProduct as Eight
open import SevenLiftDeath using (E₈)

private
  module R = Rims.At 6 15 (5 , refl) (6 , refl)
  module P = Rim.Step 6 14
  module Q = Rim.Step 6 15
  module One = Chart 1 (π'Gr 15 (S₊∙ 15)) (first 12)
  module Two = Chart 1 (π'Gr 16 (S₊∙ 15)) (second-stem 11)
  module K = Eight.Kernel

  abstract
    labels : ImageBound 2 (λ (z : fst (kerGroup E₈)) → fst z)
    labels = image-via fst (fst Q.column)
      (λ { (x , p) → Q.trace (5 , refl) (4 , refl) x p })
      (source-bound (fst Q.column) Two.bound)

abstract
  onto : isSurjective E₈
  onto y = T.rec T.squash₁ (λ { (a , p) →
    R.detect One.bound a (λ e → K.extra-nonzero (sym p ∙ e)) y })
    (P.trace (6 , refl) (5 , refl) K.extra K.extra-killed)

  bound : Bound 2 (fst (kerGroup E₈))
  bound l f = T.map (λ { (m , b) → m , λ i j p → kerGroup≡ E₈ (b i j p) }) (labels l f)
