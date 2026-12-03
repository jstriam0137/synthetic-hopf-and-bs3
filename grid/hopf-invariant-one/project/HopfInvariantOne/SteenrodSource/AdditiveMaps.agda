{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.AdditiveMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Homotopy.EilenbergMacLane.Order2
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CoefficientTrivialization

open PlusBis

private
  raise-hlevel : ∀ {ℓ} {A : Type ℓ} {n m : ℕ}
    → n ≤ m → isOfHLevel n A → isOfHLevel m A
  raise-hlevel (d , p) h = subst (λ k → isOfHLevel k _) p (isOfHLevelPlus d h)

-- Every pointed map in this range is additive. The hypotheses here are
-- connectivity/truncation theorems about actual EM spaces, not square laws.
module StableRange {ℓ ℓ'} {G : AbGroup ℓ} {H : AbGroup ℓ'}
  (n i : ℕ) (bound : i ≤ n)
  (f : EM∙ G (suc n) →∙ EM∙ H (suc (i + n))) where

  private
    k = suc (i + n)

    translated : EM G (suc n) → EM∙ G (suc n) →∙ EM∙ H k
    translated x .fst y = f .fst (x +ₖ y) -ₖ f .fst x
    translated x .snd =
      cong (λ z → f .fst z -ₖ f .fst x) (rUnitₖ (suc n) x)
      ∙ rCancelₖ k (f .fst x)

    translated-base : translated (0ₖ (suc n)) ≡ f
    translated-base = →∙Homogeneous≡ (isHomogeneousEM k)
      (funExt λ y →
        cong₂ _-ₖ_ (cong (f .fst) (lUnitₖ (suc n) y)) (f .snd)
        ∙ cong (f .fst y +ₖ_) (-0ₖ k)
        ∙ rUnitₖ k (f .fst y))

    mapping-hlevel : isOfHLevel (2 + n)
      (EM∙ G (suc n) →∙ EM∙ H k)
    mapping-hlevel = raise-hlevel (≤-+ˡ {k = 2} bound)
      (isOfHLevel↑∙ i n)

    module Null = MapsToTruncated.Nullhomotopy (suc n)
      (EM∙ G (suc n)) (isConnectedEM (suc n))
      ((EM∙ G (suc n) →∙ EM∙ H k) , f) mapping-hlevel
      (translated , translated-base)

  additive : (x y : EM G (suc n))
    → f .fst (x +ₖ y) ≡ f .fst x +ₖ f .fst y
  additive x y =
    sym (Iso.sec (addIso k (f .fst x)) (f .fst (x +ₖ y)))
    ∙ cong (_+ₖ f .fst x) (cong (λ g → g .fst y) (Null.homotopy x))
    ∙ commₖ k (f .fst y) (f .fst x)

abstract
  pointed-map-additive-below-top : ∀ {ℓ ℓ'} {G : AbGroup ℓ} {H : AbGroup ℓ'}
    (n i : ℕ) → i ≤ n
    → (f : EM∙ G (suc n) →∙ EM∙ H (suc (i + n)))
    → (x y : EM G (suc n)) → f .fst (x +ₖ y) ≡ f .fst x +ₖ f .fst y
  pointed-map-additive-below-top n i p f = StableRange.additive n i p f

-- Keeping this generic transport opaque avoids expanding a concrete
-- Steenrod operation while splitting its bounded index into < and = cases.
abstract
  bounded-cases : ∀ {ℓ} (n : ℕ) (P : (i : ℕ) → i ≤ n → Type ℓ)
    → ((i : ℕ) (p : i ≤ n) → i < n → P i p)
    → ((p : n ≤ n) → P n p)
    → (i : ℕ) (p : i ≤ n) → P i p
  bounded-cases n P below top i p with ≤-split p
  ... | inl q = below i p q
  ... | inr e = subst (λ j → (q : j ≤ n) → P j q) (sym e) top p

