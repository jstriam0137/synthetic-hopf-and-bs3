{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMRelativeComplex where

-- Three actual finite EM stages give a short complex in the actual
-- relative homotopy groups, with no auxiliary looping convention.
-- The canonical relative first differential squares to zero: evaluate
-- against the actual coordinate generators, use the proved cofiber
-- duality and cohomology d^2=0, then use the coordinate equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.FiniteEMTower
import HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality as Finite
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Duality
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Cohomology
import HopfInvariantOne.Geometry.EvaluationBilinearity as Bilinear
import HopfInvariantOne.Comparison.Homology as H

module First {X : Pointed₀} {L₀ : EMCoordinates} (observations₀ : Observations X L₀) where
  module S₀ = Stage observations₀

  module Second {L₁ : EMCoordinates} (observations₁ : Observations S₀.next L₁) where
    module S₁ = Stage observations₁
    module D₀₁ = Duality.Duality S₁.projection S₀.projection

    module Third {L₂ : EMCoordinates} (observations₂ : Observations S₁.next L₂) where
      module S₂ = Stage observations₂
      module D₁₂ = Duality.Duality S₂.projection S₁.projection
      module A₂ = Finite.StageAgreement observations₂
      module C (n : ℕ) = Cohomology.Consecutive S₂.projection S₁.projection S₀.projection ℤ/2 (3 + n)

      coordinate-square-zero : (n : ℕ) (x : πAb (2 + n) (fiber∙ S₀.projection) .fst)
        (j : Fin (EMCoordinates.count L₂)) (p : EMCoordinates.degree L₂ j ≡ 3 + n)
        → A₂.generic-coordinate-equivalence n .fst .fst
            (D₁₂.relative-first-differential n .fst (D₀₁.relative-first-differential (suc n) .fst x)) j p
          ≡ fzero
      coordinate-square-zero n x j p =
        sym (D₁₂.differential-evaluation-duality n (A₂.E.cofiber-coordinate-class n j p)
          (D₀₁.relative-first-differential (suc n) .fst x))
        ∙ sym (D₀₁.differential-evaluation-duality (suc n)
            (D₁₂.H.differential (3 + n) .fst (A₂.E.cofiber-coordinate-class n j p)) x)
        ∙ cong (λ u → Duality.relative-evaluation (2 + n) S₀.projection u .fst x)
          (C.differential-square-zero n (A₂.E.cofiber-coordinate-class n j p))
        ∙ Bilinear.Pairing.evaluation-zero (3 + n)
          (Duality.relative-to-cofiber (2 + n) S₀.projection .fst x)

      differential-square-zero : (n : ℕ) (x : πAb (2 + n) (fiber∙ S₀.projection) .fst)
        → D₁₂.relative-first-differential n .fst (D₀₁.relative-first-differential (suc n) .fst x)
          ≡ AbGroupStr.0g (πAb n (fiber∙ S₂.projection) .snd)
      differential-square-zero n x = sym (retEq (e .fst) _)
        ∙ cong (invEq (e .fst))
          ((funExt λ j → funExt λ p → coordinate-square-zero n x j p)
            ∙ sym (IsGroupHom.pres1 (e .snd)))
        ∙ retEq (e .fst) _
        where
        e = A₂.generic-coordinate-equivalence n

      complex : (n : ℕ) → H.ShortComplex ℓ-zero
      H.ShortComplex.Incoming (complex n) = πAb (2 + n) (fiber∙ S₀.projection)
      H.ShortComplex.Middle (complex n) = πAb (suc n) (fiber∙ S₁.projection)
      H.ShortComplex.Outgoing (complex n) = πAb n (fiber∙ S₂.projection)
      H.ShortComplex.incoming (complex n) = D₀₁.relative-first-differential (suc n)
      H.ShortComplex.outgoing (complex n) = D₁₂.relative-first-differential n
      H.ShortComplex.square-zero (complex n) = differential-square-zero n

      module E₂ (n : ℕ) = H.Construction (complex n)
