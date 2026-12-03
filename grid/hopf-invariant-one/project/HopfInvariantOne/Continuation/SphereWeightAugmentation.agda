{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphereWeightAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; discreteℕ; inj-m+)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial

module At (b h R : ℕ) (restores : h + R ≡ b) where
  H : ℕ → Type₀
  H r = coHomRed (8 + (h + r)) ℤ/2 (S₊∙ (8 + b))

  -- The shifted augmentation lands on the sphere of dimension 8+b.
  -- Its top-degree row is therefore the only comparison one must supply.
  module Compare {ℓ : Level} (X : ℕ → Type ℓ) (left right : (r : ℕ) → X r → H r) where
    AtWeight : ℕ → Type ℓ
    AtWeight r = (x : X r) → left r x ≡ right r x

    all : AtWeight R → (r : ℕ) → AtWeight r
    all top r with discreteℕ r R
    ... | yes e = subst AtWeight (sym e) top
    ... | no ne = λ x → vanish (left r x) ∙ sym (vanish (right r x))
      where
      unequal : 8 + (h + r) ≡ 8 + b → ⊥
      unequal e = ne (inj-m+ {m = 8 + h} (e ∙ cong (8 +_) (sym restores)))
      vanish = Initial.Initial.other-degree (7 + b) (7 + (h + r)) unequal
