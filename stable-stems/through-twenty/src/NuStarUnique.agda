{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarUnique where

-- Both indeterminacies vanish. The previously selected class
-- therefore agrees with every value of ⟨σ,2σ,ν⟩.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import HopfWitnesses using (σ₄₆; σ₅₃; ν₆₀)
open import NuStarPrimary using (X; up; Member)
open import NuStarStable using (G₁₈; InBracket)
open import EighteenIntegral using (ν*; bracket)
open import Cubical.Foundations.Equiv using (retEq; invEq)
import EtaStarCone
import EighteenSigmaZero
import FifteenNuProducts
import TodaCoset

private
  module Q = TodaCoset.For σ₄₆ (σ₅₃ ∘∙ EtaStarCone.two) ν₆₀
  module R = Q.Read (idGroupHom {G = G₁₈}) FifteenNuProducts.Maps.by-nu EighteenSigmaZero.σζ

abstract
  unique : (x y : fst G₁₈) → InBracket x → InBracket y → x ≡ y
  unique x y a b = R.independent (x , subst (λ u → u) (Q.B.agree x) a)
                                 (y , subst (λ u → u) (Q.B.agree y) b)

  identify : (x : fst X) → Member x → x ≡ ν*
  identify x a = sym (retEq (fst up) x)
    ∙ cong (invEq (fst up)) (unique _ _ a bracket) ∙ retEq (fst up) ν*
