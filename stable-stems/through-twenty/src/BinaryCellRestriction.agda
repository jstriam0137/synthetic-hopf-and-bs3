{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryCellRestriction where

-- Restriction away from the newly attached cell, and the two
-- possibilities for a class supported on that cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import SphericalBinaryHit

open IsGroupHom

module At (a : ℕ) {B : Pointed₀} (c : S₊∙ (suc a) →∙ B) where
  private module C = PointedArrow c using (Cofiber; quotient)

  module Away (d : ℕ) (gap : ¬ (suc d ≡ suc a)) where
    private
      module L = LES.Sequence c ℤ/2 (suc d) using (connecting; kernel-quotient-image-connecting)
      res = coHomHom∙ {G = ℤ/2} (2 + d) C.quotient

    abstract
      inject : isInjective res
      inject x e = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst L.connecting) (Sphere.Initial.other-degree a d gap v)
        ∙ pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x e)

      reflect : {x y : coHomRed (2 + d) ℤ/2 C.Cofiber} → fst res x ≡ fst res y → x ≡ y
      reflect = isInjective→isMono res inject

module Top (k : ℕ) {B : Pointed₀} (c : S₊∙ (2 + k) →∙ B) where
  private
    module C = PointedArrow c using (Cofiber; quotient)
    module L = LES.Sequence c ℤ/2 (2 + k) using (connecting; kernel-quotient-image-connecting)
    H : Pointed₀ → Type₀
    H = coHomRed (3 + k) ℤ/2
    δ = L.connecting
    r = coHomFun∙ {G = ℤ/2} (3 + k) C.quotient
    z : H C.Cofiber
    z = 0ₕ∙ (3 + k)

    decide : (a b : coHomRed (2 + k) ℤ/2 (S₊∙ (2 + k))) →
      ¬ (fst δ a ≡ z) → (fst δ b ≡ z) ⊎ (fst δ b ≡ fst δ a)
    decide a b live = use (SphericalBinaryHit.At.cases k a
      (λ p → live (cong (fst δ) p ∙ pres1 (snd δ))) b)
      where
      use : (b ≡ 0ₕ∙ (2 + k)) ⊎ (b ≡ a) → (fst δ b ≡ z) ⊎ (fst δ b ≡ fst δ a)
      use (inl p) = inl (cong (fst δ) p ∙ pres1 (snd δ))
      use (inr p) = inr (cong (fst δ) p)

  abstract
    cases : (x y : H C.Cofiber) → ¬ (x ≡ z) →
      r x ≡ 0ₕ∙ (3 + k) → r y ≡ 0ₕ∙ (3 + k) → T.∥ (y ≡ z) ⊎ (y ≡ x) ∥₁
    cases x y nz a b = T.rec2 T.squash₁ (λ { (v , t) (w , u) →
      T.∣ subst2 (λ p q → (q ≡ z) ⊎ (q ≡ p)) t u
        (decide v w (λ h → nz (sym t ∙ h))) ∣₁ })
      (L.kernel-quotient-image-connecting x a) (L.kernel-quotient-image-connecting y b)
