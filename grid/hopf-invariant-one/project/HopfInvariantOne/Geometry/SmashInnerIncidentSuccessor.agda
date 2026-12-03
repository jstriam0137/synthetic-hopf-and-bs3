{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashInnerIncidentSuccessor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inr)
import HopfInvariantOne.Geometry.StaircaseInnerArmSuccessor as Arm
import HopfInvariantOne.Geometry.SmashInnerCofiberOrder as Order
import HopfInvariantOne.Geometry.SmashStaircaseProjections as Smash
import HopfInvariantOne.Geometry.StaircaseProjectionComposition as Compose

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  module S = Smash.Construction F G f g using (module S; layer-projection; layer-square; selected-equivalence)
  module R = Arm.At S.S.grid n i j using (module L; module P; s; k; Middle; enter; collapse; projection)
  module O = Order.At (f (suc i)) (g (suc (n + j))) using (module P; module O; computes; normal)
  φ : R.P.selected R.s i j R.k →∙ O.P.Target
  φ = ≃∙map (S.selected-equivalence R.s i j R.k)
  private
    selected : φ ≡ ≃∙map O.P.vertical-first
    selected = refl
    underlying : typ R.L.L → typ (R.P.selected R.s i j R.k)
    underlying x = R.P.layer-projection R.s i j R.k .fst (inr (R.L.inclusion .fst x))
    actual : typ R.L.L → typ O.P.Target
    actual x = S.layer-projection R.s i j R.k .fst (inr (R.L.inclusion .fst x))
    square : (x : typ R.L.L) → actual x ≡ φ .fst (underlying x)
    square x t = S.layer-square R.s i j R.k t .fst (inr (R.L.inclusion .fst x))

    move : (x : R.Middle) → φ .fst (R.enter x) ≡ O.normal x
    move = Compose.on-quotient (φ .fst) (O.P.vertical-first .fst .fst) R.enter O.O.quotient O.normal
      (λ z t → selected t .fst z) (λ x → refl) O.computes

  projection : (x : typ R.L.L) → actual x ≡ O.normal (R.collapse x)
  projection = Compose.project actual underlying (φ .fst) R.enter R.collapse O.normal square R.projection move
