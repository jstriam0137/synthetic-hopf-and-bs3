{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleLoopDetection where

-- On Ω³Sⁿ⁺³, the square Sq² detects a class in degree 2n
-- whenever the binomial coefficient (n choose 2) is odd.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω→; Ω^→; Ω→pres∙)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
import ModTwoWhitehead
import SphericalLoopDetection
import QuadraticLoopDescent

module Bottom (r : ℕ) where
  open QuadraticLoopDescent.At r public using (Source; Target) renaming (inclusion to j)
  private n = 3 + r
  abstract
    add : (x y : typ Source) → fst j (x ∙ y) ≡ fst j x ∙ fst j y
    add x y = cong (fst (Ω^→ 2 (toSuspPointed (S₊∙ (2 + n)))))
      (Ω→pres∙ (toSuspPointed (S₊∙ (suc n))) x y)
      ∙ Ω→pres∙ (Ω→ (toSuspPointed (S₊∙ (2 + n)))) _ _

module At (r : ℕ) (odd : choose₂ (3 + r) 2 ≡ true) where
  open Bottom r
  module D = SphericalLoopDetection (suc r) 1 (r , +-comm r 2) odd (S₊∙ (6 + r)) j add
  private module E = ModTwoWhitehead.At r using (module Extend)

  abstract
    detects : T.∥ D.Witness ∥₁
    detects = D.detect λ u → E.Extend.exists (D.M.ρ ∘ u)

module Sixteen = At 11 refl
module Seventeen = At 12 refl
module TwentyOne = At 16 refl
