{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashProjectedTailNormal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sum.Base using () renaming (inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) (a : Slot n) (k : Slot (suc n)) where
  module B = Cells.At.Vertex F G f g (suc n) i j (right a) (right k) using (module L; module B; attach; normal; boundary)
  module T = Cells.At.Vertex F G f g n (suc i) j a k using (module B; normal; boundary)

  agrees : (x : typ B.L.L) → B.normal x ≡ T.normal x
  agrees (inl x) = refl
  agrees (inr x) = refl
  agrees (push x t) = refl

