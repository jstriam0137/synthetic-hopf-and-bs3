{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteBarGeometricAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; snotz; inj-m+; injSuc; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤SumRight; ≤-trans; suc-≤-suc; pred-≤-pred; isProp≤)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; trivGroupHom; idGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.FiniteAdamsAugmentationSplitting as Split
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as SphereGrade
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Extend
import HopfInvariantOne.Algebra.BoundedComparisonGeneratorLift as Lift

module Window (base w : ℕ) (room : w ≤ base) where
  private module G = Build.Window base w room using (a)
  private module T = Stages.Window base w room using (Tower; Layer)
  module At (h : ℕ) (tower : T.Tower (2 + h) (S₊∙ (G.a (2 + h)))) (range : Graded.Cutoffs) where
    private
      n = (2 + h) + base
      ample : w ≤ n
      ample = ≤-trans room (≤SumRight {n = base} {k = 2 + h})
      module First = T.Layer (tower .fst) using (module S)
      module Second = T.Layer (tower .snd .fst) using (module S; a)
      X = PointedArrow.Cofiber First.S.projection
      module Grade = SphereGrade.At range n using (target; equivalence)
      module P (r : ℕ) = Bar.In range r using (B; augmentation; augmentation-square; free-leading; unit-leading; differential)
      module Ext = Extend.At range 0 n w ample X using (Values; module In)
      module Geo (r : ℕ) (b : r ≤ w) = Exact.Window.Row base w room (tower .fst) r b using (module E)
      module S (r : ℕ) (b : r ≤ w) = Split.Window.At base w room h tower r b using (module Kernel; module Augmentation)
    TopSection = S.Augmentation.Section 0 zero-≤
    choose-top = S.Augmentation.choose 0 zero-≤
    module With (σ : TopSection) where
      private
        values : Ext.Values
        values zero b = compGroupHom (GroupEquiv→GroupHom (Grade.equivalence 0)) (σ .fst)
        values (suc r) b = trivGroupHom
        module V (r : ℕ) (b : r ≤ w) = Ext.In values r b using (extension; on-unit; on-positive-word)
        module Z = Graded.In.At range 1 0 using (Bar; module Sum)
        zero-positive : (y : Z.Bar .fst) → y ≡ AbGroupStr.0g (Z.Bar .snd)
        zero-positive = Z.Sum.hom-agreement Z.Bar idGroupHom trivGroupHom (λ q → Empty.rec (snotz (q .snd)))
      head : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r 0) (coHomRedGr (suc (n + r)) ℤ/2 X)
      head = V.extension
      -- The augmentation square holds on the full free leading term.
      square : (r : ℕ) (b : r ≤ w) (z : P.free-leading r 0 .fst) →
        Geo.E.quotient-pullback r b .fst (head r b .fst z) ≡ Grade.equivalence r .fst .fst (P.augmentation r .fst z)
      square zero b (x , y) = cong (λ z → Geo.E.quotient-pullback 0 b .fst (head 0 b .fst z)) (λ i → x , zero-positive y i)
        ∙ cong (Geo.E.quotient-pullback 0 b .fst) (V.on-unit 0 b x) ∙ σ .snd _
      square (suc r) b z = Sphere.Initial.other-degree n (n + suc r)
        (λ p → snotz (inj-m+ {m = n} (injSuc p ∙ sym (+-zero n)))) _
      module Next (r : ℕ) (b : r ≤ w) where
        private module D = Complex.Differential Second.S.projection First.S.projection ℤ/2 (Second.a + r) using (module F; differential)
        module K = S.Kernel r b using (Splitting)
        module WithKernel (κ : K.Splitting) where
          private
            module A = Lift.Into D.differential (Geo.E.quotient-pullback r b) using (module Using)
            module L = A.Using (κ .fst) (κ .snd) using (module Advance)
            module U = L.Advance {U = P.free-leading r 1} {V = P.free-leading r 0} {W = P.B r 0}
              (P.differential r 0) (P.augmentation r) (P.augmentation-square r) (head r b)
              (GroupEquiv→GroupHom (Grade.equivalence r)) (square r b) using (preimage; boundary)
          generators : AbGroupHom (P.B r 1) (coHomRedGr (Second.a + r) ℤ/2 D.F.Cofiber)
          generators = compGroupHom (P.unit-leading r 1) U.preimage
          generator-square : (z : P.B r 1 .fst) → D.differential .fst (generators .fst z)
            ≡ head r b .fst (P.differential r 0 .fst (P.unit-leading r 1 .fst z))
          generator-square z = U.boundary (P.unit-leading r 1 .fst z)
      Kernels = (r : ℕ) (b : r ≤ w) → Next.K.Splitting r b
      choose-kernels : PT.∥ Kernels ∥₁
      choose-kernels = PT.map use (finite-choice K pick)
        where
        within : (j : Fin (suc w)) → j .fst ≤ w
        within j = pred-≤-pred (<ᵗ→< {n = j .fst} {m = suc w} (j .snd))
        K = λ (j : Fin (suc w)) → Next.K.Splitting (j .fst) (within j)
        pick : (j : Fin (suc w)) → PT.∥ K j ∥₁
        pick j = PT.map fst (Split.Window.At.choose base w room h tower (j .fst) (within j))
        use : ((j : Fin (suc w)) → K j) → Kernels
        use f r b = subst (Next.K.Splitting r) (isProp≤ (within j) b) (f j)
          where j = r , <→<ᵗ {n = r} {m = suc w} (suc-≤-suc b)
      module FirstStep (κ : Kernels) where
        private
          k = (suc h) + base
          Z = PointedArrow.Cofiber Second.S.projection
          module E = Extend.At range 1 k w (≤-trans room (≤SumRight {n = base} {k = suc h})) Z using (module In)
          module F (r : ℕ) (b : r ≤ w) = E.In (λ t c → Next.WithKernel.generators t c (κ t c)) r b
            using (extension; on-unit; on-positive-word)
          module D (r : ℕ) = Complex.Differential Second.S.projection First.S.projection ℤ/2 (Second.a + r) using (differential)
        first : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r 1) (coHomRedGr (suc (k + r)) ℤ/2 Z)
        first = F.extension
        on-generator : (r : ℕ) (b : r ≤ w) (z : P.B r 1 .fst) →
          D.differential r .fst (first r b .fst (P.unit-leading r 1 .fst z)) ≡
          head r b .fst (P.differential r 0 .fst (P.unit-leading r 1 .fst z))
        on-generator r b z = cong (D.differential r .fst) (F.on-unit r b z)
          ∙ Next.WithKernel.generator-square r b (κ r b) z
