{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.DetectedImageCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.DetectedCycleClass as D
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits

module At (s t : H.ShortComplex ℓ-zero) (m : H.ChainMap s t) (small : isProp (H.ShortComplex.Incoming t .fst)) where
  private
    module S = H.Construction s using (Cycles; class)
    module T = H.Construction t using (module Hg)
    module M = H.Induced m using (onCycles; onHomologyHom)
  detect : (r : AbGroupHom (H.ShortComplex.Middle t) ℤ/2) (x : S.Cycles .fst) →
    r .fst (H.ChainMap.onMiddle m .fst (x .fst)) ≡ invEq (Bits.binary .fst) true → M.onHomologyHom .fst (S.class x) ≡ T.Hg.0g → ⊥
  detect r x = D.At.detects t small r (M.onCycles x)
