{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsAugmentationSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.FiniteAdamsLayerExactness as LES
import HopfInvariantOne.Geometry.FiniteAdamsAdditiveCycleSplitting as Split
import HopfInvariantOne.Algebra.AdditiveFiniteCycleSplitting as Linear
import HopfInvariantOne.Geometry.SphereCohomologyLinearSection as Sphere

module Window (base w : ℕ) (room : w ≤ base) where
  private module G = Build.Window base w room using (a; sphere-finite)
  private module T = Stages.Window base w room using (Tower; Layer)
  module At (h : ℕ) (tower : T.Tower (2 + h) (S₊∙ (G.a (2 + h)))) (r : ℕ) (ok : r ≤ w) where
    private module First = T.Layer (tower .fst) using (module S)
    private module Second = T.Layer (tower .snd .fst) using (module S; a; kills)
    private module Row = Exact.Window.Row base w room (tower .fst) r ok using (d; module E; onto)
    private module L = LES.Pair Second.S.projection First.S.projection (Second.a + r) (Second.kills r ok) using (module D; augmentation-exact)
    private module A = Split.Window.Row.R base w room (tower .snd .fst) r ok using (module B; read)
    private module B = Split.Window.Row.R base w room (tower .fst) r ok using (module B; read)
    module Kernel = Linear.At L.D.differential Row.E.quotient-pullback (Linear.coordinate-exponent A.B.Label A.read)
      (G.sphere-finite (2 + h) r ok) B.B.Label B.B.enumeration B.read using (Splitting; choose)
    module Augmentation = Sphere.At.From ((2 + h) + base) (((2 + h) + base) + r)
      (coHomRedGr Row.d ℤ/2 (PointedArrow.Cofiber First.S.projection)) (Linear.coordinate-exponent B.B.Label B.read) Row.E.quotient-pullback Row.onto using (Section; choose)
    Choices = Kernel.Splitting × Augmentation.Section
    choose : PT.∥ Choices ∥₁
    choose = PT.map2 _,_ (Kernel.choose L.augmentation-exact) Augmentation.choose
