{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarGradedCoefficientAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-zero)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as E
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op

-- Extend at a fixed vector first. The sum eliminator is checked at an
-- arbitrary exponent-two target, without unfolding native bar coefficients.
module Extend (e : ℕ) (Y : AbGroup ℓ-zero) (two : Bit.Line.Two Y) (act : BasisWord e → Y .fst) where
  eval : AbGroupHom (Op.At.Free e) Y
  eval = UP.⊕HIT→H-hom (BasisWord e) (λ _ → Scalars .fst) (λ _ → Scalars .snd) Y
    (λ θ → Bit.Line.hom Y two (act θ))
  named : (θ : BasisWord e) → eval .fst (Op.At.Sum.basis e θ .fst true) ≡ act θ
  named θ = refl

module At (range : G.Cutoffs) (s g : ℕ) where
  private module B = E.Bar range s using (Y; two; action)
  module In (e : ℕ) where
    private module Extension (z : B.Y g .fst) = Extend e (B.Y (g + e)) (B.two (g + e)) (λ θ → B.action g e θ z) using (eval; named)
    eval : (z : B.Y g .fst) → AbGroupHom (Op.At.Free e) (B.Y (g + e))
    eval = Extension.eval
    named : (z : B.Y g .fst) (θ : BasisWord e) → eval z .fst (Op.At.Sum.basis e θ .fst true) ≡ B.action g e θ z
    named = Extension.named
