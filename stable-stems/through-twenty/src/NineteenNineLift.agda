{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenNineLift where

-- The old E₉ kernel exhausts the two-primary part of the tenth
-- stem. Hence every two-primary class on S¹⁰ lifts to S⁹.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import ThreeByThree using (send; Period)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Image)
open import NineLetterFibre using (James; Agreement; extension; module L)
open import NineSuspensionKernel using (module Degree)
import EighteenNineBound as Old
import FullBinaryBoundary
import TenthComplete

module J = Degree 26 5 refl
A₁₀ = π'Gr 28 (S₊∙ 10)
module With (lower : Lower {Old.X} 16 Old.c) (image : Image 8 Old.c Old.E₉) where
  module On (h : James) (a : Agreement h) where
    private module N = Old.On h a using (module Exact)
    module R = J.On h a
    module Test = FullBinaryBoundary.At Old.c Old.E₉ idGroupHom
      (λ r → kerGroup≡ (Torsion.scale Old.X Old.c (2 ^ r)))
      (π'-comm 27 {A = S₊∙ 19}) N.Exact.boundary N.Exact.previous
      0 2 5 (TenthComplete.stable 7) refl (inverse 3 2 2 1 refl) 7 lower image using (detects)

    abstract
      hit : (r : ℕ) (x : fst A₁₀) → Period (2 ^ r) A₁₀ x → isInIm J.E₉ x
      hit r x u = R.Exact.exact x (Test.detects r _
        (send {n = 2 ^ r} (L.H h 27) x u) (N.Exact.following x))

  abstract
    lift : (r : ℕ) (x : fst A₁₀) → Period (2 ^ r) A₁₀ x → isInIm J.E₉ x
    lift r x t = T.rec T.squash₁ (λ { (h , a) → On.hit h a r x t }) extension
