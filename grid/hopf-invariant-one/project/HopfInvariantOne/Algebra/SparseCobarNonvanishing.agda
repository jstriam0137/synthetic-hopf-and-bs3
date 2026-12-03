{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseCobarNonvanishing where

-- The specific four-slot representative with exponents (0,j,j,j)
-- survives in normalized homogeneous Milnor cobar cohomology for j≥5.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.SparseFourthWords as Words
import HopfInvariantOne.Algebra.SparseCobarPair as Pair
import HopfInvariantOne.Algebra.CubicFourthBoundary as Boundary
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full

module Construction (r : ℕ) where
  private
    module W = Words.Construction r using (d; lo; module First; module Second)
    d = W.d
    module H = BG.Cohomology d 3 using (Homology; class; classHom; cycle≡; boundaryHom; image→class-zero; module Zg; module Hg)
    module X = Pair.Construction r using (first; second; cannot-both-vanish)
    module C = Boundary.Construction W.lo using (explicit-source; boundary)
    module P = AbGroupStr (Full.A 4 .snd)
    both = X.first H.Zg.+ X.second
    boundary : H.boundaryHom .fst C.explicit-source ≡ both
    boundary = H.cycle≡ {x = H.boundaryHom .fst C.explicit-source} {y = both}
      (kerGroup≡ (BG.discard d 4) (kerGroup≡ (MN.Normalized.tests 4)
        (C.boundary ∙ sym (cong₂ P._+_ W.First.raw W.Second.raw))))
    sum-zero : H.class X.first H.Hg.+ H.class X.second ≡ H.Hg.0g
    sum-zero = sym (IsGroupHom.pres· (H.classHom .snd) X.first X.second)
      ∙ H.image→class-zero both PT.∣ C.explicit-source , boundary ∣₁
  h₀hⱼ³ : H.Homology .fst
  h₀hⱼ³ = H.class X.first
  nonzero : h₀hⱼ³ ≡ H.Hg.0g → ⊥
  nonzero zero = X.cannot-both-vanish zero
    (sym (H.Hg.+IdL (H.class X.second)) ∙ cong (H.Hg._+ H.class X.second) (sym zero) ∙ sum-zero)
