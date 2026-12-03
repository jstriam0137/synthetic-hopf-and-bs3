{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.UniversalSmashPairingTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ModTwoFundamentalCofiber as F
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.UniversalSmashCupLine as Line

-- A natural operation of this degree is determined by a single spherical value.
module At (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    d = p + q
    K = EM∙ ℤ/2
    u : (n : ℕ) → coHomRed n ℤ/2 (K n)
    u n = ST.∣ idfun∙ (K n) ∣₂
  Pairing : Type₁
  Pairing = (X Y : Pointed₀) → coHomRed p ℤ/2 X → coHomRed q ℤ/2 Y → coHomRed d ℤ/2 (X ⋀∙ Y)
  module From (op : Pairing)
    (pull : (X Y : Pointed₀) (f : X →∙ K p) (g : Y →∙ K q) → coHomFun∙ d (f ⋀→∙ g) (op (K p) (K q) (u p) (u q))
      ≡ op X Y ST.∣ f ∣₂ ST.∣ g ∣₂) where
    sphere-value = op (S₊∙ p) (S₊∙ q) ST.∣ F.At.fundamental i ∣₂ ST.∣ F.At.fundamental j ∣₂
    module Nonzero (test : ¬ (sphere-value ≡ 0ₕ∙ d)) where
      private
        universal = op (K p) (K q) (u p) (u q)
        f = F.At.fundamental i
        g = F.At.fundamental j
        nz : ¬ (universal ≡ 0ₕ∙ d)
        nz h = test (sym (pull (S₊∙ p) (S₊∙ q) f g) ∙ cong (coHomFun∙ d (f ⋀→∙ g)) h
          ∙ IsGroupHom.pres1 (coHomHom∙ d (f ⋀→∙ g) .snd))
      agrees : (X Y : Pointed₀) (x : coHomRed p ℤ/2 X) (y : coHomRed q ℤ/2 Y) → op X Y x y ≡ Cup.At.cross X Y p q x y
      agrees X Y = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ a b →
        sym (pull X Y a b) ∙ cong (coHomFun∙ d (a ⋀→∙ b)) (Line.At.unique-nonzero i j universal nz)
        ∙ Cup.Pullback.natural a b p q (u p) (u q)
        ∙ cong₂ (Cup.At.cross X Y p q) (cong ST.∣_∣₂ (∘∙-idʳ a)) (cong ST.∣_∣₂ (∘∙-idʳ b))
