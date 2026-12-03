{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; trivGroupHom; compGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FiniteBarGeometricAugmentation as Head
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Sphere
import HopfInvariantOne.Geometry.FiniteBarHeadValues as Heads
import HopfInvariantOne.Geometry.FiniteBarGeometricWordStep as Choices
import HopfInvariantOne.Geometry.FiniteBarGeometricGeneratorLift as Lift
import HopfInvariantOne.Geometry.GeometricBarChainSquare as Square

module Window (base w : ℕ) (room : w ≤ base) (range : G.Cutoffs) where
  private
    module T = Stages.Window base w room using (Tower; Layer)
    module Gs = Build.Window base w room using (a)
    module P (r : ℕ) = Bar.In range r using (free-leading; differential)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private module L = T.Layer layer using (module S)
    k = suc h + base
    ample : w ≤ k
    ample = ≤-trans room (≤SumRight {n = base} {k = suc h})
    Z = PointedArrow.Cofiber L.S.projection
    module In (s : ℕ) = Ext.At range s k w ample Z using (Values; module In)
  module Pair (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ) where
    private
      module U = Row (t .fst) using (module In; ample)
      module V = Row (t .snd .fst) using (module In; k; ample)
      module L = T.Layer (t .fst) using (module S)
      module M = T.Layer (t .snd .fst) using (module S)
    module From (u : U.In.Values s) (v : V.In.Values (suc s)) where
      private
        module D (r : ℕ) = Geo.Differential M.S.projection L.S.projection ℤ/2 (suc (V.k + r)) using (differential)
        module Low (r : ℕ) (b : r ≤ w) = U.In.In s u r b using (extension)
        module High (r : ℕ) (b : r ≤ w) = V.In.In (suc s) v r b using (extension)
      Law = (r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc s) .fst) → D.differential r .fst (High.extension r b .fst z) ≡ Low.extension r b .fst (P.differential r s .fst z)
      module Test = Square.At.From range s V.k w V.ample U.ample M.S.projection L.S.projection v u using (OnGenerators; complete)

  -- Additional layers are finitely many dependent choices, with a chain
  -- equation on the complete leading bar group at every bounded degree.
  Tail : (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ)
    (u : Row.In.Values (t .fst) s) (v : Row.In.Values (t .snd .fst) (suc s)) → Type₀
  Tail zero t s u v = Unit
  Tail (suc h) t s u v = Σ[ z ∈ Row.In.Values (t .snd .snd .fst) (suc (suc s)) ]
    (Pair.From.Law h (t .snd) (suc s) v z × Tail h (t .snd) (suc s) v z)

  extend : (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ)
    (u : Row.In.Values (t .fst) s) (v : Row.In.Values (t .snd .fst) (suc s)) →
    Pair.From.Law h t s u v → PT.∥ Tail h t s u v ∥₁
  extend zero t s u v current = PT.∣ tt ∣₁
  extend (suc h) {X} t s u v current = PT.rec PT.squash₁ make Choice.choose
    where
    module Choice = Choices.Window.At base w room {h = h} {X = X} t range using (Splittings; choose)
    module U (r : ℕ) (b : r ≤ w) = Row.In.In (t .fst) s u r b using (extension)
    module V (r : ℕ) (b : r ≤ w) = Row.In.In (t .snd .fst) (suc s) v r b using (extension)
    module Next (σ : Choice.Splittings) where
      private module A (r : ℕ) (b : r ≤ w) = Lift.Window.At.With.Advance base w room {h = h} {X = X} t r b range (σ r b) s (V.extension r b) (U.extension r b) (current r b) using (generators; generator-square)
      z : Row.In.Values (t .snd .snd .fst) (suc (suc s))
      z = A.generators
      private module Z (r : ℕ) (b : r ≤ w) = Row.In.In (t .snd .snd .fst) (suc (suc s)) z r b using (on-unit)
      private module D (r : ℕ) (b : r ≤ w) = Lift.Window.At base w room {h = h} {X = X} t r b range using (incoming)
      private module N = Pair.From h (t .snd) (suc s) v z using (Law; module Test)
      law : N.Law
      law = N.Test.complete (λ r b y → cong (D.incoming r b .fst) (Z.on-unit r b y) ∙ A.generator-square r b y)
    make : Choice.Splittings → PT.∥ Tail (suc h) t s u v ∥₁
    make σ = PT.map (λ rest → Next.z σ , Next.law σ , rest) (extend h (t .snd) (suc s) v (Next.z σ) (Next.law σ))

  module SphereTower (h : ℕ) (t : T.Tower (2 + h) (S₊∙ (Gs.a (2 + h)))) where
    private
      module A = Head.Window.At base w room h t range using (TopSection; choose-top; module With)
      module S = Sphere.At range ((2 + h) + base) using (equivalence)
    module Start (σ : A.TopSection) where
      first : Row.In.Values (t .fst) 0
      first = Heads.Window.At.Chosen.values base w room h t range σ
      private module H = A.With σ using (Kernels; choose-kernels; square; module Next; module FirstStep)
      module Kernel (κ : H.Kernels) where
        second : Row.In.Values (t .snd .fst) 1
        second r b = H.Next.WithKernel.generators r b (κ r b)
        private module N = Pair.From h t 0 first second using (Law; module Test)
        law : N.Law
        law = N.Test.complete (λ r b z → H.FirstStep.on-generator κ r b z ∙ sym (Heads.Window.At.Chosen.computes base w room h t range σ r b
          (P.differential r 0 .fst (Bar.In.unit-leading range r 1 .fst z))))
        remaining : PT.∥ Tail h t 0 first second ∥₁
        remaining = extend h t 0 first second law
      open H public using (square) renaming (choose-kernels to choose)

    Comparison = Σ[ σ ∈ A.TopSection ] Σ[ κ ∈ A.With.Kernels σ ] Tail h t 0 (Start.first σ) (Start.Kernel.second σ κ)
    comparison : PT.∥ Comparison ∥₁
    comparison = PT.rec PT.squash₁ (λ σ → PT.rec PT.squash₁ (λ κ → PT.map (λ rest → σ , κ , rest)
      (Start.Kernel.remaining σ κ)) (Start.choose σ)) A.choose-top
