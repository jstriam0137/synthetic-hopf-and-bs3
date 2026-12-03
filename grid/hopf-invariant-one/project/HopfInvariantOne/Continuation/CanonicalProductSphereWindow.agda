{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalProductSphereWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Continuation.ProductSphereWindow as Window
import HopfInvariantOne.Continuation.ProductNativeWindow as Native
import HopfInvariantOne.Continuation.CanonicalDiagonalWindow as Diagonal

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c) where

  u = b + (7 + c)
  room : w ≤ u
  room = ≤-trans fits ((7 + c) , +-comm (7 + c) b)
  private
    module S = Window.At b c w fits fits′
    module T = Selected.Window u w room
    A = Sphere.Factor.Continuation b w fits
    B = Sphere.Factor.Continuation c w fits′
  exact : (x : A) (y : B) → S.Factors.Exact x y
  exact x y = D.augmentation , D.higher
    where module D = Diagonal.At b c w fits fits′ x y

  module Into (x : A) (y : B) (t : T.SphereTower) where
    private
      module D = Diagonal.At b c w fits fits′ x y
      module N = Native.At b c u w fits fits′ room x y
      module U = N.Into t (S.Factors.orientation x y) D.augmentation D.higher
    open S.Factors.From x y (exact x y) t public using (Map; degree₃; degree₄)
    open U public using (OrientedExtension; extension; induced)
    comparison : PT.∥ Map ∥₁
    comparison = PT.map induced extension

  open S.ExactConvolutions exact public using (Comparisons; comparison)
