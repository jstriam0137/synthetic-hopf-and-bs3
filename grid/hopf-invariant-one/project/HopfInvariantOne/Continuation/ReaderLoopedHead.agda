{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedHead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteBarGeometricAugmentation as Aug
import HopfInvariantOne.Geometry.FiniteBarHeadValues as Head
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LoopedCofiberAugmentation as Pull
import HopfInvariantOne.Geometry.LoopedSphereFundamental as Sphere
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Rows
import HopfInvariantOne.Geometry.RestrictedForwardAugmentedHomotopy as Htpy
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Continuation.ReaderLoopedTower as Tower
import HopfInvariantOne.Continuation.ReaderSphereBarHead as Or

module At (b l w v : ℕ) (room : w ≤ b) (room' : v ≤ b + l) (fits : v ≤ w) (range : G.Cutoffs) (h : ℕ) where
  private
    n = (2 + h) + b
    m = (2 + h) + (b + l)
    X = S₊∙ (suc n)
    Y = S₊∙ (suc m)
    module S = Stages.Window b w room using (Tower; module Layer)
    module T = Stages.Window (b + l) v room' using (Tower; module Layer)
    module M = Tower.Window b l w v room room' fits range using (Map; module Row)
  module On (s : S.Tower (2 + h) X) (t : T.Tower (2 + h) Y) (o : Sphere.Oriented l n m)
    (map : M.Map (2 + h) s t (Sphere.Oriented.sphere-map o)) where
    private
      p = S.Layer.S.projection (s .fst)
      q = T.Layer.S.projection (t .fst)
      f = Sphere.Oriented.sphere-map o
      Q = C.PointedArrow.Cofiber q
      j = C.PointedArrow.quotient q
      k = C.PointedArrow.quotient p
      module D = Or.At.BarHead l n m o p q (map .fst) (map .snd .fst) range using (natural)
      module P = Pull.At p q l (map .fst) f (map .snd .fst) using (base-map; augmented)
      module V = M.Row s t f map 0 using (degree; module From)
      module W = Rows.Window.Row b w v room fits range (s .fst) using (module Change)
      module S₀ = Aug.Window.At b w room h s range using (TopSection; module With)
      module T₀ = Aug.Window.At (b + l) v room' h t range using (TopSection; module With)
      module FS = Head.Window.At b w room h s range using (module Chosen)
      module FT = Head.Window.At (b + l) v room' h t range using (module Chosen)
    module With (σ : S₀.TopSection) (τ : T₀.TopSection) where
      private
        module L = FS.Chosen σ using (values; computes)
        module R = FT.Chosen τ using (values; computes)
        module N = V.From R.values using (values; module In)
        module C' = W.Change 0 using (restrict; module From)
        module A = Htpy.Window.At.From b w v room fits range h s (C'.restrict L.values) N.values using (Agrees)
        H : Pointed₀ → ℕ → Type₀
        H Z d = coHomRed d ℤ/2 Z
      abstract
        agrees : A.Agrees
        agrees t i z = cong (coHomFun∙ d k) (C'.From.agrees L.values t i z ∙ L.computes t (≤-trans i fits) z)
          ∙ S₀.With.square σ t (≤-trans i fits) z ∙ sym (D.natural t (V.degree t) (Bar.In.augmentation range t .fst z))
          ∙ cong (λ u → P.base-map d .fst (subst (H Y) (V.degree t) u)) (sym (T₀.With.square τ t i z)
              ∙ cong (coHomFun∙ d' j) (sym (R.computes t i z)))
          ∙ cong (P.base-map d .fst) (substCommSlice (H Q) (H Y) (λ i → coHomFun∙ i j) (V.degree t) _)
          ∙ sym (P.augmented d _) ∙ cong (coHomFun∙ d k) (sym (N.In.commutes t i z))
          where
          d d' : ℕ
          d = suc (n + t)
          d' = suc (m + t)
