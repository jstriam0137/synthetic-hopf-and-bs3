{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdLine where

-- Every Wang target is zero or the named threefold product h₀ hⱼ².
-- The established nonvanishing of the named product identifies it with
-- the surviving filtration-three class in each degree.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangThirdCobarSpan as Span
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangCobarTargets as Nonzero
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops
import HopfInvariantOne.Algebra.MilnorCoassociativity as P
import HopfInvariantOne.Algebra.MilnorBigraded as BG

private
  rename : {A : Type₀} (z s t : A)
    → (t ≡ z → ⊥) → ((x : A) → PT.∥ (x ≡ z) ⊎ (x ≡ s) ∥₁)
    → (x : A) → PT.∥ (x ≡ z) ⊎ (x ≡ t) ∥₁
  rename z s t nz upper x = PT.rec PT.squash₁
    (λ { (inl h) → Empty.rec (nz h) ; (inr h) → PT.map (λ { (inl e) → inl e ; (inr e) → inr (e ∙ sym h) }) (upper x) })
    (upper t)

module General (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  private
    module H = BG.Cohomology d 2
    module S = Span.At d r degree
  abstract
    names : (t : H.Homology .fst) → (t ≡ H.Hg.0g → ⊥)
      → (x : H.Homology .fst) → PT.∥ (x ≡ H.Hg.0g) ⊎ (x ≡ t) ∥₁
    names t nz = rename H.Hg.0g S.standard t nz S.spans

module At (r : ℕ) where
  private
    module O = Ops.At (suc r)
    d = O.target-degree
    module H = BG.Cohomology d 2
    degree : d ≡ Family.At.d (suc r)
    degree = cong₂ (λ a b → (1 + a) + b) (P.twoPower-agrees (4 + r)) (P.twoPower-agrees (4 + r))
  abstract
    third-line : (x : O.Target .fst) → PT.∥ (x ≡ H.Hg.0g) ⊎ (x ≡ O.expected) ∥₁
    third-line = General.names d r degree O.expected (Nonzero.At.target-nonzero (suc r))
