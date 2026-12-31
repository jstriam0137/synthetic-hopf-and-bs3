{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthRightTrace where

-- For the right nullhomotopy in ⟨ν₆,η₉,E⁷x⟩, fixing any liftable
-- stable component removes the entire right-hand ambiguity.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module SeventeenTenStable where
  -- The suspension out of S⁹ detects the full stabilization kernel
  -- in stem seventeen, even though stabilization is not yet onto.
  open import Cubical.Data.Nat using (ℕ)
  open import SuspensionComposition using (iterate)
  open import SuspensionThrough using (split)
  open import SeventeenNineKernel using (X; E₉)
  import SeventeenTen as Ten
  import SeventeenElevenMono as Eleven
  import TwelveNuSquare as Twelve
  import SeventeenDescent as D
  import StableIterate
  import IndexedSuspensions as I

  up = iterate 26 9 36
  rise = iterate 25 8 37
  abstract
    injective : isInjective up
    injective x t = Ten.injective x (Eleven.injective _ (Twelve.injective _
      (D.lower _ (D.injective _ (StableIterate.At.mono 35 18 0 refl 27 _
        (sym (I.Classes.unpack 62 45 _ _ (split 26 9 9 27 x)) ∙ t))))))

    kernel : (x : fst X) → isInKer rise x → isInKer E₉ x
    kernel x t = injective _ (sym (I.Classes.unpack 62 45 _ _ (split 25 8 1 36 x)) ∙ t)

open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import LowProducts using (ν; η)
open import TwentySixthRightKernel using (post)
open import SeventeenNineKernel using (X)
open SeventeenTenStable using (rise; kernel)
import HigherStems.TodaNullVariation as V
import TwentySixthRightKernel as K
import TwentySixthRise as R

abstract
  invisible : (x : fst X) → isInKer rise x → isInKer post x
  invisible x p = K.kernel x (kernel x p)

module For (g : S₊∙ 18 →∙ S₊∙ 3) where
  open R.At g using (h; module B)
  module D = V.For (ν 1) (η 6) h
  abstract
    agrees : (a : B.LeftNull) (p q : B.RightNull) →
      isInKer rise ∣ D.right-difference p q ∣₂ →
      B.value (a , p) ≡ B.value (a , q)
    agrees a p q t = D.right-variation a p q (invisible _ t)
