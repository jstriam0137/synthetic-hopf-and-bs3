{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ThreeFactorPolynomialStep where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool.Base using (Bool; _and_)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable using (Exponents)
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F

one-step : ∀ i (f : Exponents → Bool) → Exponents → Bool
one-step i f (a , b , c) = F.total i λ j → F.total (i ∸ j) λ k →
  let l = (i ∸ j) ∸ k in choose₂ a j and ((choose₂ b k and choose₂ c l) and f (a + j , b + k , c + l))

expand : List ℕ → (Exponents → Bool) → Exponents → Bool
expand [] target = target
expand (i ∷ is) target = one-step i (expand is target)
