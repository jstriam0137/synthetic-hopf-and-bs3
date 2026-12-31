{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfReader where

-- Read an observation on a lift along a Hopf map. Only vanishing
-- reflection on this cone is needed of the boundary row. In fixed
-- dimensions a row equality proves it without reindexing arithmetic.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import EvaluateLift

module At (d r n : ℕ) (f : S₊∙ n →∙ S₊∙ d) where
  module C = PointedArrow f

  Detects : Type
  Detects = (x : coHomRed d ℤ/2 C.Cofiber) → ¬ (coHomFun∙ d C.quotient x ≡ 0ₕ∙ d) →
    ¬ (Sq.SqRed⁺ d r x ≡ 0ₕ∙ (d + r))

  module Test {X L : Pointed₀} (q : X →∙ L)
    (a : coHomRed d ℤ/2 L) (b : coHomRed n ℤ/2 (fiber∙ q)) (db : coHomRed (suc n) ℤ/2 L) where
    module V = EvaluateLift.At q using (module On; Boundary; Y; p)
    open V using (Y; p)
    Boundary : Type
    Boundary = V.Boundary n b db

    Restriction : Type
    Restriction = (z : C.Cofiber →∙ L) → coHomFun∙ (suc n) z db ≡ 0ₕ∙ (suc n) →
      Sq.SqRed⁺ d r (coHomFun∙ d z a) ≡ 0ₕ∙ (d + r)

    abstract
      reads : Boundary → Restriction → Detects →
        (u : S₊∙ d →∙ X) (v : S₊∙ n →∙ Y) → p ∘∙ v ≡ u ∘∙ f →
        ¬ (coHomFun∙ d u (coHomFun∙ d q a) ≡ 0ₕ∙ d) → ¬ (coHomFun∙ n v b ≡ 0ₕ∙ n)
      reads bd restrict sq u v e nz = F.detects n b db bd
        (λ zero → sq (coHomFun∙ d F.evaluate a)
          (λ z → nz (sym (F.restrict d a) ∙ z)) (restrict F.evaluate zero))
        where module F = V.On f u v e
