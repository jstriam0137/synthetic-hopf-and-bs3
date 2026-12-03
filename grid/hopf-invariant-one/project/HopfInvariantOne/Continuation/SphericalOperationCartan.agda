{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalOperationCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Bilinear
import HopfInvariantOne.Continuation.SphericalSquareCartan as Sq

import HopfInvariantOne.Continuation.GradedSphericalOperation as Span

module At (X : Pointed₀) (m : ℕ) (y : coHomRed (suc m) ℤ/2 (S₊∙ (suc m))) where
  private
    q = suc m
    S = S₊∙ q
    Z = X ⋀∙ S
    module V = Span.Tagged Z using (after-regrading)
    module C = Cup.At X S using (cross)
    map : (d : ℕ) → AbGroupHom (coHomRedGr d ℤ/2 X) (coHomRedGr (d + q) ℤ/2 Z)
    map d = Bilinear.At.left-hom X S d q y
    module M = Span.Across X Z (_+ q) map using (Squares; module From)
    square : M.Squares
    square i d x = V.after-regrading (Sq.At.degree X d m i) (map (d + i) .fst (SqRed⁺ d i x))
      (SqRed⁺ (d + q) i (map d .fst x)) (Sq.At.On.commutes X d m i x y)
  module In (k e : ℕ) (stable : e < suc k) (higher : e < suc (k + q)) (x : coHomRed (suc k) ℤ/2 X) where
    open M.From.In square k (k + q) e stable higher x (C.cross (suc k) q x y) refl (Sq.At.degree X (suc k) m e)
      public using (natural)
