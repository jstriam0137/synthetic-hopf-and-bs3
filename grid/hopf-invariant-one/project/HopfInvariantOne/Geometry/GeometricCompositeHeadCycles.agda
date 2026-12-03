{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricCompositeHeadCycles where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteBarGeometricAugmentation as Forward
import HopfInvariantOne.Geometry.FiniteGeometricBarAugmentation as Reverse
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Sphere
import HopfInvariantOne.Geometry.CohomologyLayerComplex as C
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.ReducedModTwoExponent as Two
import HopfInvariantOne.Algebra.BoundedComparisonGeneratorLift as Lift

module Window (base w : ℕ) (room : w ≤ base) where
  private
    module Gs = Build.Window base w room using (a)
    module T = Stages.Window base w room using (Tower; Layer)
  module At (h : ℕ) (t : T.Tower (2 + h) (S₊∙ (Gs.a (2 + h)))) (range : G.Cutoffs) where
    module F = Forward.Window.At base w room h t range using (TopSection; module With; choose-top)
    private
      module U = Reverse.Window.At base w room h t range using (head; square)
      module A = T.Layer (t .fst) using (module S)
      module B = T.Layer (t .snd .fst) using (module S; a)
      module S = Sphere.At range ((2 + h) + base) using (equivalence; target)
    module Start (σ : F.TopSection) where
      module B₀ = F.With σ using (head; square; Kernels; choose-kernels)
      module In (r : ℕ) (b : r ≤ w) where
        private
          module D = C.Differential B.S.projection A.S.projection ℤ/2 (B.a + r) using (module F; module Q; differential)
          module R = Exact.Window.Row base w room (t .fst) r b using (d; module E)
        H = coHomRedGr R.d ℤ/2 D.Q.Cofiber
        Next = coHomRedGr (B.a + r) ℤ/2 D.F.Cofiber
        d : AbGroupHom Next H
        d = D.differential
        ε : AbGroupHom H (S.target r)
        ε = R.E.quotient-pullback
        composite : AbGroupHom H H
        composite = compGroupHom (U.head r b) (B₀.head r b)
        defect : AbGroupHom H H
        defect = addGroupHom H H composite idGroupHom
        augmentation : (x : H .fst) → ε .fst (composite .fst x) ≡ ε .fst x
        augmentation x = B₀.square r b (U.head r b .fst x) ∙ cong (S.equivalence r .fst .fst) (U.square r b x)
          ∙ secEq (S.equivalence r .fst) (ε .fst x)
        closed : (x : H .fst) → ε .fst (defect .fst x) ≡ AbGroupStr.0g (S.target r .snd)
        closed x = IsGroupHom.pres· (ε .snd) (composite .fst x) x
          ∙ cong (λ y → AbGroupStr._+_ (S.target r .snd) y (ε .fst x)) (augmentation x)
          ∙ Two.doubles R.d (S₊∙ (Gs.a (2 + h))) _
        module Lifts (κ : B₀.Kernels) where
          private module L = Lift.Into.Using.Closed d ε (κ r b .fst) (κ r b .snd) defect closed using (preimage; boundary)
          lift : AbGroupHom H Next
          lift = L.preimage
          covers : (x : H .fst) → d .fst (lift .fst x) ≡ defect .fst x
          covers = L.boundary
