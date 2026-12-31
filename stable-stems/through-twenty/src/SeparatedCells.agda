{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeparatedCells where

-- A cone with cells in separated positive dimensions. Restriction
-- and pinch identify the two mod-two coordinates without choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; predℕ)
open import Cubical.Data.Nat.Order using (_<_; <-trans; <-suc; <→≢)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as P
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyPuppe as Puppe
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.CofiberBottomGenerator as Generator
open import StemSeven.CellCollapse using (collapse)

H : ℕ → Pointed₀ → Type₀
H d Y = coHomRed d ℤ/2 Y

abstract
  sphere-generator : (d : ℕ) (x : H (2 + d) (S₊∙ (2 + d))) → ¬ (x ≡ 0ₕ∙ (2 + d)) →
    x ≡ ST.∣ Sphere.Initial.fundamental (suc d) ∣₂
  sphere-generator d = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
    (λ z nz → cong ST.∣_∣₂ (Generator.Sphere.nonnull-is-generator d z (λ p → nz (cong ST.∣_∣₂ p))))

module Cone (a b : ℕ) (f : S₊∙ (2 + a) →∙ S₊∙ (2 + b))
  (gap : 2 + b < 2 + a) where
  open PointedArrow f using (Cofiber; quotient)
  pinch : Cofiber →∙ S₊∙ (3 + a)
  pinch = collapse , refl

  private
    module L = Exact.Exact f ℤ/2 (2 + b)
      using (quotient-pullback; restriction; zero-restriction-surjective-quotient)
    module K = Puppe.CofiberTerm f ℤ/2 (2 + b)
      using (connecting-pullback; kernel-quotient-image-connecting)
    module U = Puppe.CofiberTerm f ℤ/2 (3 + a)
      using (connecting-pullback; kernel-quotient-image-connecting)
    module V = Puppe.SuspensionTerm f ℤ/2 (3 + a)
      using (kernel-connecting-image-suspended; suspended-restriction)
    separate : ¬ (2 + b ≡ 3 + a)
    separate = <→≢ (<-trans gap <-suc)

    abstract
      low-inj : isInjective L.quotient-pullback
      low-inj x p = PT.rec (ST.squash₂ _ _) (λ { (y , eq) → sym eq
        ∙ cong (fst K.connecting-pullback) (Sphere.Initial.other-degree (2 + a) (suc b) separate y)
        ∙ IsGroupHom.pres1 (snd K.connecting-pullback) })
        (K.kernel-quotient-image-connecting x p)

      high-inj : isInjective U.connecting-pullback
      high-inj x p = PT.rec (ST.squash₂ _ _) (λ { (y , eq) → sym eq
        ∙ cong (fst V.suspended-restriction)
          (Sphere.Initial.other-degree (2 + b) (2 + a) (λ q → <→≢ gap (cong predℕ (sym q))) y)
        ∙ IsGroupHom.pres1 (snd V.suspended-restriction) })
        (V.kernel-connecting-image-suspended x p)

      comparison : connecting∙ (fst f) ≡ pinch
      comparison i = funExt pointwise i , refl
        where
        pointwise : (x : typ Cofiber) → fst (connecting∙ (fst f)) x ≡ fst pinch x
        pointwise (P.inl tt) = refl
        pointwise (P.inr _) = refl
        pointwise (P.push _ j) = refl

  abstract
    bottom : isEquiv (coHomFun∙ {G = ℤ/2} (2 + b) quotient)
    bottom = isEmbedding×isSurjection→isEquiv
      (injEmbedding ST.squash₂ (isInjective→isMono L.quotient-pullback low-inj) ,
       L.zero-restriction-surjective-quotient
         (λ x → Sphere.Initial.other-degree (suc a) (suc b) (<→≢ gap) (fst L.restriction x)))

    top : isEquiv (coHomFun∙ {G = ℤ/2} (3 + a) pinch)
    top = subst (λ q → isEquiv (coHomFun∙ {G = ℤ/2} (3 + a) q)) comparison
      (isEmbedding×isSurjection→isEquiv
        (injEmbedding ST.squash₂ (isInjective→isMono U.connecting-pullback high-inj) ,
         λ x → U.kernel-quotient-image-connecting x
           (Sphere.Initial.other-degree (suc b) (2 + a) (λ q → separate (sym q))
             (coHomFun∙ (3 + a) quotient x))))

    generator : (x : H (3 + a) Cofiber) → ¬ (x ≡ 0ₕ∙ (3 + a)) →
      x ≡ coHomFun∙ (3 + a) pinch ST.∣ Sphere.Initial.fundamental (2 + a) ∣₂
    generator x nz = sym (secEq (pull , top) x) ∙ cong pull (sphere-generator (suc a) y nonzero)
      where
      pull : H (3 + a) (S₊∙ (3 + a)) → H (3 + a) Cofiber
      pull = coHomFun∙ {G = ℤ/2} (3 + a) pinch
      y : H (3 + a) (S₊∙ (3 + a))
      y = invEq (pull , top) x
      nonzero : ¬ (y ≡ 0ₕ∙ (3 + a))
      nonzero p = nz (sym (secEq (pull , top) x) ∙ cong pull p
        ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} (3 + a) pinch)))
