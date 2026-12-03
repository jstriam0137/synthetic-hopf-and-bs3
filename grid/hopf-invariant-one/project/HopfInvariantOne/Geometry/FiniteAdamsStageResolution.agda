{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsStageResolution where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsLayerExactness as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyExact as LES
import HopfInvariantOne.Geometry.StableFreeEMLayer as Free

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room using (Tower; Layer; sphere)
  module Row {h : ℕ} {X : Pointed₀} (x : T.Layer h X) (r : ℕ) (inside : r ≤ w) where
    private module L = T.Layer x using (module S; obs; a; k; weak; minimum; simple; stable; upper; kills)
    d = L.a + r
    module E = LES.Exact L.S.projection ℤ/2 d using (quotient-pullback; zero-restriction-surjective-quotient)
    onto : isSurjective E.quotient-pullback
    onto = E.zero-restriction-surjective-quotient (L.kills r inside)
    open Free.At.In L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum
      d (L.stable r inside) (L.upper r inside) public using (Model; equivalence; word-vector; word; on-word)
  module Triple {h : ℕ} {X : Pointed₀} (tower : T.Tower (3 + h) X) where
    module First = T.Layer (tower .fst) using (module S; kills; kills-preceding)
    module Second = T.Layer (tower .snd .fst) using (module S; kills; kills-preceding)
    module Third = T.Layer (tower .snd .snd .fst) using (module S; a; kills)
    module In (r : ℕ) (within : r ≤ w) where
      d = Third.a + r
      module Q = Exact.Triple Third.S.projection Second.S.projection First.S.projection d (Third.kills r within)
        (First.kills-preceding r within) using (module D; kernel-to-image; image-to-kernel)
      open Q public using (kernel-to-image; image-to-kernel)
      open Q.D public using (differential-square-zero)
      module Augmentation = Exact.Pair Second.S.projection First.S.projection (suc d) (Second.kills r within) using (augmentation-exact)
