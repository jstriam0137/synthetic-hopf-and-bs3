{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CofiberBottomComparison where

-- Compare composites on the bottom cell of a cofiber. If every
-- map out of the top kills the chosen class, then any two maps
-- into a loop space agreeing on the bottom agree on that class.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; north; south; merid; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import Puppe using (Maps; module Loops)
open ST using (∣_∣₂)
open IsGroupHom

S : Pointed₀ → Pointed₀
S X = Susp∙ (typ X)

E : {X Y : Pointed₀} → X →∙ Y → S X →∙ S Y
E f = suspFun∙ (fst f)

up : {X Y : Pointed₀} → X →∙ Ω Y → S X →∙ Y
up = Iso.fun ΩSuspAdjointIso

up₂ : {X Y : Pointed₀} → X →∙ Ω (Ω Y) → S (S X) →∙ Y
up₂ f = up (up f)

abstract
  compose : {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Z) →
    E (g ∘∙ f) ≡ E g ∘∙ E f
  compose f g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

  natural : {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Ω Z) →
    up (g ∘∙ f) ≡ up g ∘∙ E f
  natural f g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

  twice : {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Ω (Ω Z)) →
    up₂ (g ∘∙ f) ≡ up₂ g ∘∙ E (E f)
  twice f g = cong up (natural f g) ∙ natural (E f) (up g)

  point : {X Y : Pointed₀} → up (const∙ X (Ω Y)) ≡ const∙ _ _
  point = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

  mono : {X Y : Pointed₀} (f g : X →∙ Ω Y) → ∣ up f ∣₂ ≡ ∣ up g ∣₂ → ∣ f ∣₂ ≡ ∣ g ∣₂
  mono {X} {Y} f g = isoFunInjective (ST.setTruncIso (ΩSuspAdjointIso {A = X} {B = Y})) ∣ f ∣₂ ∣ g ∣₂

module Along {A B X : Pointed₀} (d : A →∙ B) (β : X →∙ PointedArrow.Cofiber d) where
  private module C = PointedArrow d using (Cofiber; quotient)
  M = C.Cofiber
  j = C.quotient
  q = connecting∙ (fst d)
  t = q ∘∙ β

  module Once (Y : Pointed₀) (kill : (u : S (S A) →∙ Y) → ∣ u ∘∙ E t ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
    private
      module L = Loops Y using (module Sequence; H; pull)
      module R = L.Sequence d using (at-cone; collapse; restrict)

    abstract
      vanishes : (x : Maps M (Ω Y)) → isInKer R.restrict x → isInKer (L.pull β) x
      vanishes x p = T.rec (ST.squash₂ _ _) (λ { (v , e) → cong (fst (L.pull β)) (sym e) ∙ off v })
        (ker∈im (R.at-cone x) p)
        where
        off : (v : Maps (S A) (Ω Y)) → isInKer (L.pull β) (fst R.collapse v)
        off = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (∘∙-assoc u q β)
          ∙ mono (u ∘∙ t) (const∙ _ _) (cong ∣_∣₂ (natural t u) ∙ kill (up u) ∙ cong ∣_∣₂ (sym point))

    private
      module U = GroupStr (snd (L.H M))
      module V = GroupStr (snd (L.H B))
      module W = GroupStr (snd (L.H X))
      pull = L.pull β

    abstract
      same : (f g : Maps M (Ω Y)) → fst R.restrict f ≡ fst R.restrict g →
        fst pull f ≡ fst pull g
      same f g p = GroupTheory.·CancelR (L.H X) (W.inv (fst pull g))
        (sym (pres· (snd pull) f (U.inv g) ∙ cong (fst pull f W.·_) (presinv (snd pull) g))
          ∙ vanishes (f U.· U.inv g) (pres· (snd R.restrict) f (U.inv g)
            ∙ cong₂ V._·_ p (presinv (snd R.restrict) g) ∙ V.·InvR _)
          ∙ sym (W.·InvR _))

      compare : (f g : S M →∙ Y) →
        ∣ f ∘∙ E j ∣₂ ≡ ∣ g ∘∙ E j ∣₂ →
        ∣ f ∘∙ E β ∣₂ ≡ ∣ g ∘∙ E β ∣₂
      compare f g h = sym (cong ∣_∣₂ (along β f))
        ∙ cong (ST.map up) (same ∣ lower f ∣₂ ∣ lower g ∣₂
          (mono _ _ (cong ∣_∣₂ (along j f) ∙ h ∙ cong ∣_∣₂ (sym (along j g)))))
        ∙ cong ∣_∣₂ (along β g)
        where
        lower : (S M →∙ Y) → M →∙ Ω Y
        lower = Iso.inv ΩSuspAdjointIso
        along : {Z : Pointed₀} (a : Z →∙ M) (u : S M →∙ Y) →
          up (lower u ∘∙ a) ≡ u ∘∙ E a
        along a u = natural a (lower u) ∙ cong (_∘∙ E a) (Iso.sec ΩSuspAdjointIso u)

  module Twice (Y : Pointed₀) (kill : (u : S (S (S A)) →∙ Y) →
      ∣ u ∘∙ E (E t) ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
    private
      top : (u : S (S A) →∙ Ω Y) → ∣ u ∘∙ E t ∣₂ ≡ ∣ const∙ _ _ ∣₂
      top u = mono (u ∘∙ E t) (const∙ _ _) (cong ∣_∣₂ (natural (E t) u)
        ∙ kill (up u) ∙ cong ∣_∣₂ (sym point))

      module F = Once (Ω Y) top using (same)

    abstract
      compare : (f g : S (S M) →∙ Y) →
        ∣ f ∘∙ E (E j) ∣₂ ≡ ∣ g ∘∙ E (E j) ∣₂ →
        ∣ f ∘∙ E (E β) ∣₂ ≡ ∣ g ∘∙ E (E β) ∣₂
      compare f g h = sym (cong ∣_∣₂ (along β f))
        ∙ cong (ST.map up₂) (F.same ∣ lower f ∣₂ ∣ lower g ∣₂
          (mono _ _ (mono _ _ (cong ∣_∣₂ (along j f) ∙ h ∙ cong ∣_∣₂ (sym (along j g))))))
        ∙ cong ∣_∣₂ (along β g)
        where
        lower : (S (S M) →∙ Y) → M →∙ Ω (Ω Y)
        lower u = Iso.inv ΩSuspAdjointIso (Iso.inv ΩSuspAdjointIso u)
        along : {Z : Pointed₀} (a : Z →∙ M) (u : S (S M) →∙ Y) →
          up₂ (lower u ∘∙ a) ≡ u ∘∙ E (E a)
        along a u = twice a (lower u) ∙ cong (_∘∙ E (E a))
          (cong up (Iso.sec ΩSuspAdjointIso (Iso.inv ΩSuspAdjointIso u)) ∙ Iso.sec ΩSuspAdjointIso u)
