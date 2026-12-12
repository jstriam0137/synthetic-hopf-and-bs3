{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3OctonionicExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import CofiberLoopPower
open import BS3OctonionicProjection using (projection; Plane; line)

private module P = CofiberLoopPower.On 14 (S₊∙ 8) projection

-- The restriction is a homotopy on the entire bottom sphere S⁸. The
-- k-fold power is taken on loops in S⁹ with the suspension unit as input.
Extension : ℕ → Type₀
Extension k = Σ[ r ∈ (typ Plane → typ (Ω (S₊∙ 9))) ]
  ((b : S₊ 8) → r (fst line b) ≡ fst (P.power k) b)

extension-test : (k : ℕ) → P.Null k ≃ T.∥ Extension k ∥₁
extension-test k = propBiimpl→Equiv (ST.squash₂ _ _) T.squash₁
  (P.null→extension k) (T.rec (ST.squash₂ _ _) (P.extension→null k))
