{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NativeWholeCoefficientDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.RegradedBarActionDifferential as Boundary
import HopfInvariantOne.Geometry.FreeBarGradedCoefficientAction as Evaluation
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Words

module At (range : G.Cutoffs) (s g e : ℕ) where
  private
    module B = Boundary.Bar range s using (d; module High; module Low; action)
    module High = Evaluation.At.In range (suc s) g e using (eval; named)
    module Low = Evaluation.At.In range s g e using (eval; named)
  module On (z : B.High.Y g .fst) where
    private
      t = g + e
      dz = B.d g .fst z
      lhs rhs : AbGroupHom (Op.At.Free e) (B.Low.Y t)
      lhs = compGroupHom (High.eval z) (B.d t)
      rhs = Low.eval dz
      test : (θ : BasisWord e) → lhs .fst (Words.word e θ) ≡ rhs .fst (Words.word e θ)
      test θ = cong (B.d t .fst) (High.named z θ) ∙ B.action g e θ z ∙ sym (Low.named dz θ)
    abstract
      commutes : (a : Op.At.Free e .fst) → B.d t .fst (High.eval z .fst a) ≡ Low.eval dz .fst a
      commutes = Words.At.complete e (B.Low.Y t) lhs rhs test
