{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalLeftOperationCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-assoc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀comm→∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Bilinear
import HopfInvariantOne.Continuation.SphericalSquareCartan as Sq
import HopfInvariantOne.Continuation.ReducedExternalCupSymmetry as Exchange
import HopfInvariantOne.Continuation.GradedSphericalOperation as Span

module At (X : Pointed₀) (m : ℕ) (u : coHomRed (suc m) ℤ/2 (S₊∙ (suc m))) where
  private
    S = S₊∙ (suc m)
    q = suc m
    module X₀ = Span.Tagged X
    module L = Span.Tagged (S ⋀∙ X)
    module R = Span.Tagged (X ⋀∙ S)
    swap : S ⋀∙ X →∙ X ⋀∙ S
    swap = ⋀comm→∙
    transfer : R.Total → L.Total
    transfer (d , y) = d , coHomFun∙ d swap y
    map : (d : ℕ) → AbGroupHom (coHomRedGr d ℤ/2 X) (coHomRedGr (q + d) ℤ/2 (S ⋀∙ X))
    map d = Bilinear.At.right-hom S X q d u
    module M = Span.Across X (S ⋀∙ X) (q +_) map using (Squares; include; module From)
    other : X₀.Total → R.Total
    other (d , x) = d + q , Cup.At.cross X S d q x u
    symmetry : (d : ℕ) (x : X₀.H d) → M.include (d , x) ≡ transfer (other (d , x))
    symmetry d x = L.after-regrading (+-comm q d) (map d .fst x)
      (coHomFun∙ (d + q) swap (Cup.At.cross X S d q x u)) (sym (Exchange.At.cross S X q d u x))
    square : M.Squares
    square i d x =
      symmetry (d + i) (SqRed⁺ d i x)
      ∙ cong transfer (R.after-regrading (Sq.At.degree X d m i) (Cup.At.cross X S (d + i) q (SqRed⁺ d i x) u)
        (SqRed⁺ (d + q) i (Cup.At.cross X S d q x u)) (Sq.At.On.commutes X d m i x u))
      ∙ L.same-degree ((d + q) + i) (SqRed⁺-natural (d + q) i swap (Cup.At.cross X S d q x u))
      ∙ cong (L.square i) (sym (symmetry d x))
  squares : M.Squares
  squares = square
  module In (k e : ℕ) (stable : e < suc k) (higher : e < suc (m + suc k)) (x : X₀.H (suc k)) where
    open M.From.In square k (m + suc k) e stable higher x (map (suc k) .fst x) refl (+-assoc q (suc k) e)
      public using (natural)
