{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorFiniteResolution where

-- Every finite exterior ring has its actual graded free resolution
-- of the trivial F₂ module. The terms are literal free-module HITs.
-- Degree extraction of the actual tensor contraction supplies each
-- cycle lift constructively; no exactness or comparison is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.ExteriorTensorBasis as B
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorFreeContraction as C
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as A
import HopfInvariantOne.Algebra.ExteriorGradedDifferential as G
import HopfInvariantOne.Algebra.FreeResolutionComparison as Resolution

module Construction (n : ℕ) where
  R = CommRing→Ring (B.Ring n)
  K = A.Trivial n
  private
    module Gr = G.Construction n
    module AS = AbGroupStr (D.At.Group n .snd)

  Index : ℕ → Type₀
  Index = Gr.At.Index

  complex : Resolution.FreeComplex R K Index
  complex .Resolution.FreeComplex.differential = Gr.differential
  complex .Resolution.FreeComplex.augmentation =
    compLeftModuleHom (Gr.At.include-linear zero) (A.At.augmentation n)
  complex .Resolution.FreeComplex.differential-squared = Gr.differential-squared
  complex .Resolution.FreeComplex.augmentation-differential x =
    cong (A.At.augmentation n .fst) (Gr.include-differential zero x)
    ∙ A.At.augmentation-differential n (Gr.At.include 1 .fst x)

  augmented-complex : Resolution.AugmentedComplex R K
  augmented-complex = Resolution.asComplex complex

  private
    whole-cycle : (q : ℕ) (x : Gr.At.Free q .fst)
      → Resolution.Closed.Cycle augmented-complex q x
      → D.differential n .fst (Gr.At.include q .fst x) ≡ AS.0g
    whole-cycle zero x closed = Gr.degree-zero-differential x
    whole-cycle (suc q) x closed = sym (Gr.include-differential q x)
      ∙ cong (Gr.At.include q .fst) closed ∙ IsGroupHom.pres1 (Gr.At.include q .snd)

    whole-augmentation : (q : ℕ) (x : Gr.At.Free q .fst)
      → Resolution.Closed.Cycle augmented-complex q x
      → C.At.augmentation n .fst (Gr.At.include q .fst x) ≡ false
    whole-augmentation zero x closed = closed
    whole-augmentation (suc q) x closed = A.At.positive-augmentation n q x

  cycle-lift : (q : ℕ) (x : Gr.At.Free q .fst)
    → Resolution.Closed.Cycle augmented-complex q x → Gr.At.Free (suc q) .fst
  cycle-lift q x closed = Gr.At.extract (suc q) .fst (C.At.homotopy n .fst (Gr.At.include q .fst x))

  cycle-lift-law : (q : ℕ) (x : Gr.At.Free q .fst) (closed : Resolution.Closed.Cycle augmented-complex q x)
    → Gr.differential q .fst (cycle-lift q x closed) ≡ x
  cycle-lift-law q x closed = sym (Gr.extract-differential q (C.At.homotopy n .fst (Gr.At.include q .fst x)))
    ∙ cong (Gr.At.extract q .fst)
      (C.At.cycle-primitive n (Gr.At.include q .fst x) (whole-cycle q x closed) (whole-augmentation q x closed))
    ∙ Gr.At.extract-include q x

  splitting : Resolution.Splitting augmented-complex
  splitting .Resolution.Splitting.choose-zero = A.At.initial-section n
  splitting .Resolution.Splitting.covers-zero = A.At.initial-section-law n
  splitting .Resolution.Splitting.choose-cycle = cycle-lift
  splitting .Resolution.Splitting.covers-cycle = cycle-lift-law
