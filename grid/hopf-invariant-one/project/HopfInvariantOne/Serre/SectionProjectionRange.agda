{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.SectionProjectionRange where

-- Above the level of the pointwise truncations, a Whitehead section
-- stage has the actual homotopy groups of the whole section space.
-- This is the finite target-vanishing input for path-fibration pages.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.HITs.Truncation using (isOfHLevelTrunc)
open import HopfInvariantOne.Geometry.HomotopyLES
import HopfInvariantOne.Serre.SectionTower as Sections
import HopfInvariantOne.Serre.HomotopyVanishing as Vanishing
import HopfInvariantOne.Serre.ExactGroupEquivalence as Exact

hlevel-monotone : {ℓ : Level} {A : Type ℓ} (n m : ℕ)
  → n ≤ m → isOfHLevel n A → isOfHLevel m A
hlevel-monotone n m (d , equal) h = subst (λ k → isOfHLevel k _) equal (isOfHLevelPlus d h)

module Construction {ℓ ℓ' : Level} {X : Type ℓ} (A : X → Pointed ℓ') (q : ℕ) where
  module S = Sections.Construction A

  TruncatedSections : Pointed (ℓ-max ℓ ℓ')
  TruncatedSections = Πᵘ∙ X (λ x → S.W.truncated x q)

  truncation : S.Sections →∙ TruncatedSections
  truncation .fst a x = S.W.truncation-unit x q .fst (a x)
  truncation .snd = refl

  fiber-iso : Iso (typ (S.Stage q)) (typ (fiber∙ truncation))
  fiber-iso .Iso.fun a = (λ x → a x .fst) , (λ i x → a x .snd i)
  fiber-iso .Iso.inv (a , p) x = a x , λ i → p i x
  fiber-iso .Iso.sec (a , p) = refl
  fiber-iso .Iso.ret a = refl

  fiber-equivalence : S.Stage q ≃∙ fiber∙ truncation
  fiber-equivalence = isoToEquiv fiber-iso , refl

  truncated-sections-hlevel : isOfHLevel (suc q) (typ TruncatedSections)
  truncated-sections-hlevel = isOfHLevelΠ (suc q) λ _ → isOfHLevelTrunc (suc q)

  module Range (t : ℕ) (bound : q ≤ 3 + t) where
    module L = FiberLES truncation

    lower-truncated : isOfHLevel (4 + t) (typ TruncatedSections)
    lower-truncated = hlevel-monotone (suc q) (4 + t) (suc-≤-suc bound) truncated-sections-hlevel

    lower-zero : isContr (πAb (suc t) TruncatedSections .fst)
    lower-zero = Vanishing.truncated-homotopy-contractible TruncatedSections (3 + t) lower-truncated

    upper-zero : isContr (πAb (suc (suc t)) TruncatedSections .fst)
    upper-zero = Vanishing.truncated-homotopy-contractible TruncatedSections (4 + t)
      (isOfHLevelSuc (4 + t) lower-truncated)

    module E = Exact.Construction
      (L.boundary (suc t)) (L.projection (suc t)) (L.forward (suc t))
      (L.kernel-projection (suc t)) (L.kernel-forward (suc t)) upper-zero lower-zero

    equivalence : AbGroupEquiv (πAb (suc t) (S.Stage q)) (πAb (suc t) S.Sections)
    equivalence = compGroupEquiv (πIso fiber-equivalence (suc (suc t))) E.equivalence

    stage-from-sections-contractible : isContr (πAb (suc t) S.Sections .fst)
      → isContr (πAb (suc t) (S.Stage q) .fst)
    stage-from-sections-contractible = isOfHLevelRespectEquiv 0 (invEquiv (equivalence .fst))
