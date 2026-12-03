{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseMixedArmCupRead where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.SphericalStaircaseSecondaryLift as Formula
import HopfInvariantOne.Geometry.RelativeMixedCupEvaluation as Product
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mix
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join

module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B) (tower : TowerSix ℓ-zero) where
  private
    module J = Join.Construction X Y f g using (module N)
    module U = TowerSix tower
    high = U.i₃ ∘∙ U.i₄
    module R = RingStr (ℤ/2Ring .snd)
    module E (n : ℕ) = Eval.Evaluation ℤ/2 n using (evaluate)
  module Corner (m : J.N.P →∙ U.X₃) (h : J.N.Kar →∙ U.X₅) (square : m ∘∙ J.N.k ≡ high ∘∙ h)
    (conn : isConnected 3 (typ (fiber∙ high))) (hom : isHomogeneous (fiber∙ U.i₃)) where
    module C = Formula.At.Corner X Y f g tower m h square conn hom using (module Mixed; module On)
    module On (p q : ℕ) (x : πAb p J.N.F .fst) (y : πAb q J.N.G .fst) where
      private
        k = (2 + p) + q
        module P = C.On p q x y using (left; right; left-mixed; right-mixed)
        module Q = C.Mixed.On p q x y using (x₀; y₀)
      module Test (u : coHomRed (3 + k) ℤ/2 (PointedArrow.Cofiber U.i₃)) where
        private
          module L = Product.At.With U.i₃ C.Mixed.left-mixed p q u using (pulled; module On)
          module T = Product.At.With U.i₃ C.Mixed.right-mixed p q u using (pulled; module On)
          eval = D.relative-evaluation k U.i₃ u .fst
        left-class = L.pulled
        right-class = T.pulled
        left-reads : eval (P.left .fst) ≡ E.evaluate (p + (2 + q)) left-class .fst
          (Mix.At.loop-product p q X J.N.G Q.x₀ y)
        left-reads = cong eval P.left-mixed ∙ L.On.reads Q.x₀ y
        right-reads : eval (P.right .fst) ≡ E.evaluate (p + (2 + q)) right-class .fst
          (Mix.At.loop-product p q J.N.F Y x Q.y₀)
        right-reads = cong eval P.right-mixed ∙ T.On.reads x Q.y₀
        left : (v : coHomRed (2 + p) ℤ/2 X) (w : coHomRed (2 + q) ℤ/2 J.N.G)
          → left-class ≡ Cup.At.cross X J.N.G (2 + p) (2 + q) v w
          → eval (P.left .fst) ≡ E.evaluate p v .fst Q.x₀ R.· E.evaluate q w .fst y
        left v w e = cong eval P.left-mixed ∙ L.On.on-external Q.x₀ y v w e
        right : (v : coHomRed (2 + p) ℤ/2 J.N.F) (w : coHomRed (2 + q) ℤ/2 Y)
          → right-class ≡ Cup.At.cross J.N.F Y (2 + p) (2 + q) v w
          → eval (P.right .fst) ≡ E.evaluate p v .fst x R.· E.evaluate q w .fst Q.y₀
        right v w e = cong eval P.right-mixed ∙ T.On.on-external x Q.y₀ v w e
