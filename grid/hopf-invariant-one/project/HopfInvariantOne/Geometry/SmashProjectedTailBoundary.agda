{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashProjectedTailBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sum.Base using () renaming (inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells

import HopfInvariantOne.Geometry.SmashProjectedTailNormal as Normal

private
  transfer : ∀ {ℓ} {X : Pointed ℓ} {U W : Type ℓ} (δ : X →∙ Susp∙ U)
    (p q : X →∙ Susp∙ W) (l r : U → W)
    → p ≡ suspFun∙ l ∘∙ δ → q ≡ suspFun∙ r ∘∙ δ → ((x : U) → l x ≡ r x) → p ≡ q
  transfer δ p q l r a b faces = a ∙ cong (λ h → suspFun∙ h ∘∙ δ) (funExt faces) ∙ sym b

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) (a : Slot n) (k : Slot (suc n)) where
  module N = Normal.At F G f g n i j a k using (module B; module T; agrees)
  boundary : N.B.B.projected ≡ N.T.B.projected
  boundary = transfer (Cof.connecting∙ (N.B.attach .fst)) N.B.B.projected N.T.B.projected
    N.B.normal N.T.normal N.B.boundary N.T.boundary N.agrees
