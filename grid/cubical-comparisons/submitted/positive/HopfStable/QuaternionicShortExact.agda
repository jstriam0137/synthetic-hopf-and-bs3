{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.QuaternionicShortExact where

-- The spherical fibre inclusion is null on pi7 because pi3(S7)=0.
-- This strengthens the actual quaternionic LES to a short exact sequence
-- without any Hopf-invariant normalization or order-12 hypothesis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂; isSetPathImplicit)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import HopfStable.Quaternionic as Quaternionic

private
  constant-compose : {A B C : Pointed₀} (g : A →∙ B)
    → const∙ B C ∘∙ g ≡ const∙ A C
  constant-compose g = ΣPathP (refl , sym (rUnit refl))

  constant-kills-pi7 : (x : π' 7 (S₊∙ 3))
    → fst (π'∘∙Hom 6 (const∙ (S₊∙ 3) (S₊∙ 7))) x ≡ 1π' 7
  constant-kills-pi7 = ST.elim (λ _ → isSetPathImplicit)
    (λ g → cong ∣_∣₂ (constant-compose g))

  sphere-maps-kill-pi7 : (f : S₊∙ 3 →∙ S₊∙ 7) (x : π' 7 (S₊∙ 3))
    → fst (π'∘∙Hom 6 f) x ≡ 1π' 7
  sphere-maps-kill-pi7 f x =
    cong (ST.rec squash₂ (λ g → fst (π'∘∙Hom 6 g) x))
      (isContr→isProp Quaternionic.pi3S7-contractible ∣ f ∣₂ (1π' 3))
    ∙ constant-kills-pi7 x

  MapsKillPi7 : Pointed₀ → Type₀
  MapsKillPi7 F = (f : F →∙ S₊∙ 7) (x : π' 7 F)
    → fst (π'∘∙Hom 6 f) x ≡ 1π' 7

  maps-kill-is-prop : (F : Pointed₀) → isProp (MapsKillPi7 F)
  maps-kill-is-prop F = isPropΠ2 (λ _ _ → squash₂ _ _)

  pointed-sphere-maps-kill : {F : Pointed₀} → F ≃∙ S₊∙ 3 → MapsKillPi7 F
  pointed-sphere-maps-kill chart =
    subst MapsKillPi7 (sym (ua∙ (fst chart) (snd chart))) sphere-maps-kill-pi7

module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Q = Quaternionic.Construction e raw leftAtUnit rightAtUnit

  fibre-inclusion7-zero : (x : π' 7 Q.LES.fib)
    → fst Q.fibre-inclusion7 x ≡ 1π' 7
  fibre-inclusion7-zero =
    PT.rec (maps-kill-is-prop Q.LES.fib) pointed-sphere-maps-kill
      Q.fibre-merely-pointed-sphere (fst , refl)

  fibre-to-integers-zero : (x : π' 7 Q.LES.fib)
    → fst Q.fibre-to-integers x ≡ GroupStr.1g (snd ℤGroup)
  fibre-to-integers-zero x =
    cong (invEq (fst Q.source-degree-basis)) (fibre-inclusion7-zero x)
    ∙ IsGroupHom.pres1 (snd (invGroupEquiv Q.source-degree-basis))

  -- Together with Q.integer-exact-at-pi7S4 and Q.connecting7-surjective:
  --       0 → Z --degree-to-hopf--> pi7(S4) → pi6(F) → 0.
  degree-to-hopf-injective : isInjective Q.degree-to-hopf
  degree-to-hopf-injective z kernel =
    PT.rec (GroupStr.is-set (snd ℤGroup) z _)
      (λ { (a , image) → sym image ∙ fibre-to-integers-zero a })
      (ker∈im (Q.exact-at-integers z) kernel)

  degree-to-hopf-monomorphism : isMono Q.degree-to-hopf
  degree-to-hopf-monomorphism = isInjective→isMono Q.degree-to-hopf degree-to-hopf-injective
