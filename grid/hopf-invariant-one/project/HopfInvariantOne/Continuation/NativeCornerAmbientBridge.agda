{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeCornerAmbientBridge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Corner
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.ProductCornerWindow as Window
import HopfInvariantOne.Continuation.NativeVerticalCofiberTest as Test
import HopfInvariantOne.Continuation.NativeShiftedCornerVertex as Vertex
import HopfInvariantOne.Continuation.NativeVerticalTensorChart as Chart

module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) where
  private
    module C = Window.At (Smash.smashGrid X Y f g)
    module K = Corner.At X (λ j → Y (suc j)) f (λ j → g (suc j)) 1 0
    module V = Vertex.At X Y f g
    ff = f 1 ∘∙ f 2
    gg = g 1 ∘∙ g 2
    module N = Test.At (X 3) (Y 3) (ff .fst) (gg .fst)
    module H = Chart.At (X 3) (Y 3) (gg .fst)
    k = C.corner 2
    m = K.middle
    a = K.N.J.U.left
    v = V.vertex ∘∙ (idfun∙ (X 3) ⋀→∙ V.rebase)
    d₄ = C.d 4
  module Into {Z₃ Z₄ Z₅ : Pointed₀} (j : Z₄ →∙ Z₃) (l : Z₅ →∙ Z₄)
    (φ : C.C 4 →∙ Z₃) (ψ : C.C 5 →∙ Z₄) (sq : φ ∘∙ d₄ ≡ j ∘∙ ψ)
    (top : K.N.Kar →∙ Z₅) (corner : ((φ ∘∙ k) ∘∙ m) ∘∙ K.N.k ≡ (j ∘∙ l) ∘∙ top)
    (hom : isHomogeneous (fiber∙ j)) where
    module G = Test.Arrow d₄ j ψ φ sq
    module P = N.Along j l ((φ ∘∙ k) ∘∙ m) top corner hom
    module On (p q : ℕ) (u : coHomRed (3 + ((2 + p) + q)) ℤ/2 (PointedArrow.Cofiber j)) where
      private
        d = 3 + ((2 + p) + q)
        module F = Exact.Functor ℤ/2 d
        module T = P.Test p q u
        z = coHomFun∙ d (PointedArrow.quotient j) u
        ass : (((φ ∘∙ k) ∘∙ m) ∘∙ a) ≡ φ ∘∙ V.native
        ass = ∘∙-assoc (φ ∘∙ k) m a ∙ ∘∙-assoc φ k (m ∘∙ a) ∙ cong (φ ∘∙_) (sym (∘∙-assoc k m a))
      layer = G.In.pull d u
      test = T.test
      abstract
        agrees : coHomFun∙ d H.C.quotient test ≡ coHomFun∙ d v (coHomFun∙ d (PointedArrow.quotient d₄) layer)
        agrees = T.ambient ∙ F.compose a ((φ ∘∙ k) ∘∙ m) z ∙ cong (λ h → coHomFun∙ d h z) ass
          ∙ sym (F.compose V.native φ z) ∙ V.reads ℤ/2 d (coHomFun∙ d φ z)
          ∙ cong (coHomFun∙ d v) (sym (G.In.on-ambient d u))
