{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17ThirdLine where

-- The exceptional (3,17) group is F₂ on its precise named product.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.Cutoff17CobarSpan as Span
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops
import HopfInvariantOne.Algebra.WangCobarTargets as Targets
import HopfInvariantOne.Algebra.WangThirdLineEquivalence as Binary
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.WangThirdMayFamilies as F

private
  rename : {X : Type₀} (z s t : X) → (t ≡ z → ⊥) →
    ((x : X) → PT.∥ (x ≡ z) ⊎ (x ≡ s) ∥₁) → (x : X) → PT.∥ (x ≡ z) ⊎ (x ≡ t) ∥₁
  rename z s t nz upper x = PT.rec PT.squash₁
    (λ { (inl e) → Empty.rec (nz e) ; (inr e) → PT.map (λ { (inl p) → inl p ; (inr p) → inr (p ∙ sym e) }) (upper x) })
    (upper t)

module General (d : ℕ) (degree : d ≡ F.At.d 0) where
  private
    module H = BG.Cohomology d 2
    module S = Span.At d degree
  abstract
    names : (t : H.Homology .fst) → (t ≡ H.Hg.0g → ⊥) →
      (x : H.Homology .fst) → PT.∥ (x ≡ H.Hg.0g) ⊎ (x ≡ t) ∥₁
    names t nz = rename H.Hg.0g S.standard t nz S.spans

private
  module O = Ops.At 0
  module H = BG.Cohomology O.target-degree 2
  nz = Targets.At.target-nonzero 0
abstract
  third-line : (x : O.Target .fst) → PT.∥ (x ≡ H.Hg.0g) ⊎ (x ≡ O.expected) ∥₁
  third-line = General.names O.target-degree refl O.expected nz
private module E = Binary.Binary.Spanned O.Target O.expected nz third-line
open E public using (equivalence; generator; zero)
