{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricCoefficientBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Algebra.BoundedRowRegrading as Transport
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction as Act
import HopfInvariantOne.Geometry.StableOperationGradedProduct as O
import HopfInvariantOne.Geometry.StableReducedOperationAction as Op
import HopfInvariantOne.Geometry.CohomologyLayerComplex as D
import HopfInvariantOne.Geometry.StableOperationLayerBoundary as Law

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C)
  (k w : ℕ) (lo : w ≤ k) (hi : w ≤ suc k) where
  private
    X = PointedArrow.Cofiber f
    Y = PointedArrow.Cofiber g
    module S = Act.At X k w lo using (small; H; module In)
    module T = Act.At Y (suc k) w hi using (small; H; module In)
    P Q : ℕ → AbGroup ℓ-zero
    P u = coHomRedGr (suc u) ℤ/2 X
    Q u = coHomRedGr (suc (suc u)) ℤ/2 Y
    δ : (u : ℕ) → AbGroupHom (P u) (Q u)
    δ u = D.Differential.differential f g ℤ/2 (suc u)
  d : (t : ℕ) → AbGroupHom (S.H t) (T.H t)
  d t = δ (k + t)
  module In (t e : ℕ) (b : t + e ≤ w) (a : O.Operations e .fst) where
    private
      p : (k + t) + e ≡ k + (t + e)
      p = sym (+-assoc k t e)
      q : (suc k + t) + e ≡ suc k + (t + e)
      q = sym (+-assoc (suc k) t e)
      module F = Law.Actual f g using (module In)
      module I = Op.At.On (k + t) e (S.small t e b) a X using (action)
      module Jj = Op.At.On (suc (k + t)) e (T.small t e b) a Y using (action)
    abstract
      linear : (x : S.H t .fst) →
        d (t + e) .fst (S.In.act t e b a .fst x) ≡ T.In.act t e b a .fst (d t .fst x)
      linear x = Transport.Absolute.natural P Q δ p (I.action .fst x)
        ∙ cong (subst (λ i → Q i .fst) p) (F.In.linear (k + t) e (S.small t e b) (T.small t e b) x a)
        ∙ cong (λ z → subst (λ v → coHomRedGr (suc v) ℤ/2 Y .fst) z (Jj.action .fst (d t .fst x)))
          (isSetℕ _ _ (cong suc p) q)
