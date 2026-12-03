{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalCellFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-trans; suc-≤-suc; ≤-+ˡ)
open import Cubical.Data.Sigma
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.CanonicalStageFiniteness as Finite
import HopfInvariantOne.Continuation.CanonicalStageView as View
import HopfInvariantOne.Continuation.FiniteCohomologyColumns as Basis
import HopfInvariantOne.Continuation.AdamsStageFaceRestriction as Faces

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits)
  (t : Canonical.Factor.Continuation c w fits′) where

  private
    module F = Canonical.Factor.On b w fits s
    module G = Canonical.Factor.On c w fits′ t
    module A = Finite.At b w fits s
    module B = Finite.At c w fits′ t
    module U = View.At b w fits s
    module V = View.At c w fits′ t

  module Pair (i j : ℕ) (fi : i ≤ 5) (gj : j ≤ 5) (r : ℕ) (le : r ≤ w) where
    private
      module I = U.View (U.view i fi)
      module J = V.View (V.view j gj)
      width = J.L.a + r
      bound : width ≤ B.floor j + w
      bound = subst (λ q → q + r ≤ B.floor j + w) (sym J.grade) (≤-+ˡ {k = B.floor j} le)
      module T = Faces.At.In b c w fits fits′ _ _ I.layer J.layer r le
      test : ℕ → (Σ[ Z ∈ Pointed₀ ] (Z →∙ F.X i)) → (Σ[ Z ∈ Pointed₀ ] (Z →∙ G.X j)) → Type₀
      test d a z = isSurjective (coHomHom∙ {G = ℤ/2} d (PointedArrow.quotient (a .snd) ⋀→∙ PointedArrow.quotient (z .snd)))

    abstract
      face : isSurjective (coHomHom∙ {G = ℤ/2} (A.floor i + (B.floor j + r))
        (PointedArrow.quotient (F.step i) ⋀→∙ PointedArrow.quotient (G.step j)))
      face = transport (λ z → test (I.grade z + (J.grade z + r)) (I.arrow z) (J.arrow z))
        (T.onto (Basis.At.columns (G.X j) width
          (connected-type-≤ 2 (suc (B.floor j)) (suc-≤-suc (suc-≤-suc zero-≤)) (B.connected j))
          (λ k h → B.ordinary j k (≤-trans h bound))))
