{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.TwoWindowBarAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteBarGeometricAugmentation as Aug
import HopfInvariantOne.Geometry.FiniteBarHeadValues as Head
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Grade
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module Window (base w h : ℕ) (room : w ≤ base)
  (t : Stages.Window.Tower base w room (2 + h) (S₊∙ (suc ((2 + h) + base))))
  (range : G.Cutoffs) where
  private
    module A = Aug.Window.At base w room h t range using (TopSection; module With)
    module T = Stages.Window base w room using (module Layer)
    module F = T.Layer (t .fst) using (module S)
  open A public using (TopSection)
  arrow = F.S.projection
  k = (2 + h) + base
  cap : w ≤ k
  cap = ≤-trans room (≤SumRight {n = base} {k = 2 + h})
  module From (σ : TopSection) where
    open Head.Window.At.Chosen base w room h t range σ public using (values)
    head = Ext.At.In.extension range 0 k w cap (Cof.PointedArrow.Cofiber arrow) values
    ε = Cof.PointedArrow.quotient arrow
    abstract
      agrees : (r : ℕ) (b : r ≤ w) (x : Bar.In.free-leading range r 0 .fst) →
        coHomFun∙ {G = ℤ/2} (suc (k + r)) ε (head r b .fst x) ≡
        Grade.At.equivalence range k r .fst .fst (Bar.In.augmentation range r .fst x)
      agrees r b x = cong (coHomFun∙ (suc (k + r)) ε) (Head.Window.At.Chosen.computes base w room h t range σ r b x)
        ∙ A.With.square σ r b x

module Pair (base w v h : ℕ) (room : w ≤ base) (fits : v ≤ w) (range : G.Cutoffs)
  (wide : Stages.Window.Tower base w room (2 + h) (S₊∙ (suc ((2 + h) + base))))
  (aux : Stages.Window.Tower base v (≤-trans fits room) (2 + h) (S₊∙ (suc ((2 + h) + base)))) where
  private
    module S = Window base w h room wide range using (TopSection; module From; k)
    module T = Window base v h (≤-trans fits room) aux range using (TopSection; module From)
  module From (s : S.TopSection) (t : T.TopSection) where
    private
      module P = S.From s
      module Q = T.From t
    abstract
      agrees : (r : ℕ) (i : r ≤ v) (x : Bar.In.free-leading range r 0 .fst) →
        let d = suc (S.k + r) in coHomFun∙ {G = ℤ/2} d P.ε (P.head r (≤-trans i fits) .fst x) ≡
            coHomFun∙ d Q.ε (Q.head r i .fst x)
      agrees r i x = P.agrees r (≤-trans i fits) x ∙ sym (Q.agrees r i x)
