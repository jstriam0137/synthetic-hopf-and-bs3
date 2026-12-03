{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorBoundaryEquality where

-- A primitive for the polynomial sum of two cycles in a common
-- homogeneous normalized complex identifies their genuine classes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full

module At (d n : ℕ) where
  private
    module H = BG.Cohomology d n using (Cycles; class; classHom; cycle≡; boundaryHom; image→class-zero; module Zg; module Hg)
    module P = AbGroupStr (Full.A (suc n) .snd)
    raw = λ (a : H.Cycles .fst) → a .fst .fst .fst
    ext : (x y : H.Cycles .fst) → raw x ≡ raw y → x ≡ y
    ext x y p = H.cycle≡ {x = x} {y = y}
      (kerGroup≡ (BG.discard d (suc n)) (kerGroup≡ (MN.Normalized.tests (suc n)) p))
    twice : (x : H.Cycles .fst) → H.class x H.Hg.+ H.class x ≡ H.Hg.0g
    twice x = sym (IsGroupHom.pres· (H.classHom .snd) x x)
      ∙ cong H.class (ext (x H.Zg.+ x) H.Zg.0g (Full.double-zero (suc n) (raw x)))
      ∙ IsGroupHom.pres1 (H.classHom .snd)

  equal : (x y : H.Cycles .fst) (b : BG.N d n .fst)
    → Full.d n .fst (b .fst .fst) ≡ raw x P.+ raw y → H.class x ≡ H.class y
  equal x y b p = sym (H.Hg.+IdR (H.class x)) ∙ cong (H.Hg._+_ (H.class x)) (sym (twice y))
    ∙ H.Hg.+Assoc (H.class x) (H.class y) (H.class y)
    ∙ cong (H.Hg._+ H.class y) sum-zero ∙ H.Hg.+IdL (H.class y)
    where
    sum-zero = sym (IsGroupHom.pres· (H.classHom .snd) x y)
      ∙ H.image→class-zero (x H.Zg.+ y) PT.∣ b , ext (H.boundaryHom .fst b) (x H.Zg.+ y) p ∣₁
