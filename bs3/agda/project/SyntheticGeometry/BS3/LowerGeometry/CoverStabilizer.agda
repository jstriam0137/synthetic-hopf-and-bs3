{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.LowerGeometry.CoverStabilizer where

-- The actual fundamental group of a set-valued marking cover is the
-- stabilizer of its monodromy.  The displayed equivalence preserves the
-- literal projection on set-truncated loops.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (group-action-on-paths)

private
  variable
    ℓ ℓ' : Level

truncated-fibre : {A : Type ℓ} {B : Type ℓ'} (set-B : isSet B)
  (f : A → B) (b : B)
  → Iso (ST.∥ fiber f b ∥₂) (fiber (ST.rec set-B f) b)
truncated-fibre {A = A} {B = B} set-B f b = iso forward backward sec ret
  where
  set-fibre : isSet (fiber (ST.rec set-B f) b)
  set-fibre = isSetΣ ST.squash₂ (λ _ → isProp→isSet (set-B _ _))

  forward : ST.∥ fiber f b ∥₂ → fiber (ST.rec set-B f) b
  forward = ST.rec set-fibre (λ { (a , p) → ST.∣ a ∣₂ , p })

  backward : fiber (ST.rec set-B f) b → ST.∥ fiber f b ∥₂
  backward = ST.sigmaElim (λ _ → ST.squash₂) (λ a p → ST.∣ a , p ∣₂)

  sec : (z : fiber (ST.rec set-B f) b) → forward (backward z) ≡ z
  sec = ST.sigmaElim (λ _ → isOfHLevelPath 2 set-fibre _ _) (λ a p → refl)

  ret : (z : ST.∥ fiber f b ∥₂) → backward (forward z) ≡ z
  ret = ST.elim (λ _ → isOfHLevelPath 2 ST.squash₂ _ _) (λ _ → refl)

module Cover {X : Type ℓ} (F : X → Type ℓ')
  (set-F : (x : X) → isSet (F x)) (x : X) (v : F x) where

  m : Σ X F
  m = x , v

  K : Group ℓ
  K = πGr 0 (X , x)

  L : Group (ℓ-max ℓ ℓ')
  L = πGr 0 (Σ X F , m)

  monodromy : K .fst → F x
  monodromy = ST.rec (set-F x) (λ p → subst F p v)

  inclusion : GroupHom L K
  inclusion = group-action-on-paths fst m

  stabilizer : Iso (L .fst) (fiber monodromy v)
  stabilizer = compIso
    (ST.setTruncIso (invIso (IsoΣPathTransportPathΣ m m)))
    (truncated-fibre (set-F x) (λ p → subst F p v) v)

  projection-agrees : (g : L .fst) → Iso.fun stabilizer g .fst ≡ inclusion .fst g
  projection-agrees = ST.elim (λ _ → isOfHLevelPath 2 ST.squash₂ _ _) (λ _ → refl)

  inclusion-injective : (g h : L .fst)
    → inclusion .fst g ≡ inclusion .fst h → g ≡ h
  inclusion-injective g h p = isoFunInjective stabilizer g h
    (Σ≡Prop (λ _ → set-F x _ _)
      (projection-agrees g ∙ p ∙ sym (projection-agrees h)))

  inclusion-lift : (g : K .fst) → monodromy g ≡ v → fiber (inclusion .fst) g
  inclusion-lift g fixed = Iso.inv stabilizer (g , fixed) ,
    sym (projection-agrees (Iso.inv stabilizer (g , fixed))) ∙ cong fst (Iso.sec stabilizer (g , fixed))

  inclusion-fixes : (g : L .fst) → monodromy (inclusion .fst g) ≡ v
  inclusion-fixes g = cong monodromy (sym (projection-agrees g))
    ∙ Iso.fun stabilizer g .snd

  module Coordinates {ℓQ : Level} (Q : Group ℓQ) (e : GroupIso Q K)
    (S : Subgroup Q)
    (to-member : (h : Q .fst) → monodromy (Iso.fun (e .fst) h) ≡ v → S .fst h .fst)
    (to-fixed : (h : Q .fst) → S .fst h .fst → monodromy (Iso.fun (e .fst) h) ≡ v) where

    read : GroupHom L Q
    read = compGroupHom inclusion (GroupIso→GroupHom (invGroupIso e))

    member : (g : L .fst) → S .fst (read .fst g) .fst
    member g = to-member _
      (cong monodromy (Iso.sec (e .fst) (inclusion .fst g)) ∙ inclusion-fixes g)

    hom : GroupHom L (Subgroup→Group Q S)
    hom .fst g = read .fst g , member g
    hom .snd = makeIsGroupHom (λ a b → Σ≡Prop (λ h → S .fst h .snd)
      (IsGroupHom.pres· (read .snd) a b))

    inverse : Subgroup→Group Q S .fst → L .fst
    inverse (h , ph) = inclusion-lift (Iso.fun (e .fst) h) (to-fixed h ph) .fst

    cover-section : (s : Subgroup→Group Q S .fst) → hom .fst (inverse s) ≡ s
    cover-section (h , ph) = Σ≡Prop (λ h → S .fst h .snd)
      (cong (Iso.inv (e .fst)) (inclusion-lift _ (to-fixed h ph) .snd)
        ∙ Iso.ret (e .fst) h)

    cover-retraction : (g : L .fst) → inverse (hom .fst g) ≡ g
    cover-retraction g = inclusion-injective _ g
      (inclusion-lift _ (to-fixed _ (member g)) .snd
        ∙ Iso.sec (e .fst) (inclusion .fst g))

    cover-subgroup-iso : GroupIso L (Subgroup→Group Q S)
    cover-subgroup-iso = iso (hom .fst) inverse cover-section cover-retraction , hom .snd

    projects : (g : L .fst)
      → Iso.fun (cover-subgroup-iso .fst) g .fst ≡ Iso.inv (e .fst) (inclusion .fst g)
    projects g = refl
