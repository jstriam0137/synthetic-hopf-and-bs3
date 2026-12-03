{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMiddleVanishes where

-- Every outgoing cycle at the shared third-line weight 2k−1 (k≥5)
-- has an explicit incoming boundary preimage in the actual May complex.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
import HopfInvariantOne.Algebra.WangMiddleCycleCoordinates as Kernel
import HopfInvariantOne.Algebra.WangMiddleImage as Image
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  private module K = Kernel.At d r degree
  open Image.At.Detected d r degree K.coordinates K.injective public using (preimage; vanish)
