{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorArmMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import HopfInvariantOne.Geometry.SmashExteriorCofiberOrder as Order
import HopfInvariantOne.Geometry.StaircaseOuterIncident as Actual
import HopfInvariantOne.Geometry.SmashExteriorArmInclusion as Inclusion

private
  compare : ∀ {ℓ} {X Y Z : Type ℓ} (φ : Y → Z) (a b : X → Y) (c : X → Z)
    → ((x : X) → a x ≡ b x) → ((x : X) → φ (b x) ≡ c x)
    → (x : X) → φ (a x) ≡ c x
  compare φ a b c side done x = cong φ (side x) ∙ done x

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  m = suc (n + j)
  module A = Actual.At F G f g n i j using (module V; φ)
  module C = Order.At (f i) (g m) using (middle; module O; module P; factor; one-arm)
  factor : C.middle →∙ C.P.Target
  factor = C.factor

  private
    selected : A.φ ≡ ≃∙map C.P.vertical-first
    selected = refl

    applied : (x : A.V.middle) → A.φ .fst (A.V.enter x) ≡ C.P.vertical-first .fst .fst (A.V.enter x)
    applied x t = selected t .fst (A.V.enter x)

    changed : (x : A.V.middle) → C.P.vertical-first .fst .fst (A.V.enter x) ≡ factor .fst x
    changed = compare (C.P.vertical-first .fst .fst) A.V.enter C.O.outer (factor .fst)
      (Inclusion.At.agrees F G f g n i j) C.one-arm

  opaque
    one-arm : (x : A.V.middle) → A.φ .fst (A.V.enter x) ≡ factor .fst x
    one-arm x = applied x ∙ changed x
