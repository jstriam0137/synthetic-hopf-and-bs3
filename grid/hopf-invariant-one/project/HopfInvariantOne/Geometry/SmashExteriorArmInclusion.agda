{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorArmInclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import HopfInvariantOne.Geometry.SmashExteriorCofiberOrder as Order
import HopfInvariantOne.Geometry.StaircaseOuterIncident as Actual

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  m = suc (n + j)
  module A = Actual.At F G f g n i j using (module V)
  module C = Order.At (f i) (g m) using (module O)


  agrees : (x : A.V.middle) → A.V.enter x ≡ C.O.outer x
  agrees (inl tt) = refl
  agrees (inr x) = refl
  agrees (push x t) = refl

