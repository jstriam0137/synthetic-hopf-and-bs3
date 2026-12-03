{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdReaderRegrade where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.MilnorProjection as M
import HopfInvariantOne.Algebra.MilnorCoassociativity as A

abstract
  align : (b a : ℕ) → suc b + suc (M.twoPower (4 + a)) ≡ 2 + (b + P.twoPower (4 + a))
  align b a = cong suc (+-suc b (M.twoPower (4 + a))) ∙ cong (λ n → 2 + (b + n)) (A.twoPower-agrees (4 + a))

module At (b a : ℕ) (T : ℕ → AbGroup ℓ-zero) (Z : AbGroup ℓ-zero) where
  abstract
    move : AbGroupHom (T (suc b + suc (M.twoPower (4 + a)))) Z → AbGroupHom (T (2 + (b + P.twoPower (4 + a)))) Z
    move = subst (λ d → AbGroupHom (T d) Z) (align b a)
    move-computes : (f : AbGroupHom (T (suc b + suc (M.twoPower (4 + a)))) Z) → move f ≡ subst (λ d → AbGroupHom (T d) Z) (align b a) f
    move-computes f = refl
