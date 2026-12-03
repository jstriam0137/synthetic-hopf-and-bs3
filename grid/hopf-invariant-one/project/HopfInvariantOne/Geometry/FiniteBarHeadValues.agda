{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteBarHeadValues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; trivGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteBarGeometricAugmentation as Aug
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Sphere
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Tower; module Layer)
  private module K = Build.Window base w room using (a)
  module At (h : ℕ) (t : T.Tower (2 + h) (S₊∙ (K.a (2 + h)))) (range : G.Cutoffs) where
    private
      m = (2 + h) + base
      more = ≤-trans room (≤SumRight {n = base} {k = 2 + h})
      module L = T.Layer (t .fst) using (module S)
      module A = Aug.Window.At base w room h t range using (TopSection; module With)
      module E = Ext.At range 0 m w more (PointedArrow.Cofiber L.S.projection) using (Values; module In)
      module S = Sphere.At range m using (equivalence)
    module Chosen (σ : A.TopSection) where
      values : E.Values
      values zero b = compGroupHom (GroupEquiv→GroupHom (S.equivalence 0)) (σ .fst)
      values (suc r) b = trivGroupHom
      private module H (r : ℕ) (b : r ≤ w) = E.In values r b using (extension)
      computes : (r : ℕ) (b : r ≤ w) (z : Bar.In.free-leading range r 0 .fst) → H.extension r b .fst z ≡ A.With.head σ r b .fst z
      computes zero b z = refl
      computes (suc r) b z = refl
