{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DoubledCone where

-- For a middle map a·2 in a Toda bracket, the degree-two Moore
-- space maps canonically to the cone, covering a on the bottom.
-- A null composite out of this Moore space gives an order-two lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; ∙Π; ∙Π∘∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
import StemSeven.EtaPre as Pre
import Toda
open ST using (∣_∣₂)

module LevelAt (n : ℕ) where
  S = S₊∙ (2 + n)
  two : S →∙ S
  two = ∙Π (idfun∙ S) (idfun∙ S)
  module M = PointedArrow two

  Twice : {D : Pointed₀} → π' (2 + n) D → π' (2 + n) D
  Twice {D} x = GroupStr._·_ (snd (π'Gr (suc n) D)) x x

  abstract
    double : {D : Pointed₀} (v : S →∙ D) → v ∘∙ two ≡ ∙Π v v
    double v = ∙Π∘∙ (suc n) (idfun∙ S) (idfun∙ S) v
      ∙ cong₂ ∙Π (∘∙-idˡ v) (∘∙-idˡ v)

    moore-period : {D : Pointed₀} (v : M.Cofiber →∙ D) →
      Twice {D} ∣ v ∘∙ M.quotient ∣₂ ≡ 1π' (2 + n)
    moore-period v = cong ∣_∣₂ (sym (double (v ∘∙ M.quotient))
      ∙ ∘∙-assoc v M.quotient two ∙ cong (v ∘∙_) M.quotient-null
      ∙ constantPointed≡ _ (funExt λ _ → snd v))

  module At {m : ℕ} {B X : Pointed₀} (u : B →∙ X) (a : S →∙ B)
    (h : S₊∙ (3 + m) →∙ S) where
    g = a ∘∙ two
    module Cone = PointedArrow g
    module Bracket = Toda.Triple u g h
    open Bracket public using (C; Left; Right; extension; coextension; projection)
    Moore = M.Cofiber

    private
      bottom = Cone.quotient ∘∙ a
      relation : bottom ∘∙ two ≡ const∙ _ _
      relation = ∘∙-assoc Cone.quotient a two ∙ Cone.quotient-null

    T : Moore →∙ C
    T = M.specified-extension bottom relation

    abstract
      triangle : T ∘∙ M.quotient ≡ Cone.quotient ∘∙ a
      triangle = M.specified-extension-codomain bottom relation

      left : Twice {X} ∣ u ∘∙ a ∣₂ ≡ 1π' (2 + n) → PT.∥ Left ∥₁
      left p = Iso.fun ST.PathIdTrunc₀Iso
        (cong ∣_∣₂ (sym (∘∙-assoc u a two) ∙ double (u ∘∙ a)) ∙ p)

      extends : (p : Left) → extension p ∘∙ Cone.quotient ≡ u
      extends p = Cone.specified-extension-codomain u p

      restricts : (p : Left) → (extension p ∘∙ T) ∘∙ M.quotient ≡ u ∘∙ a
      restricts p = ∘∙-assoc (extension p) T M.quotient
        ∙ cong (extension p ∘∙_) triangle ∙ sym (∘∙-assoc (extension p) Cone.quotient a)
        ∙ cong (_∘∙ a) (extends p)

      projects : (r : Right) → projection ∘∙ coextension r ≡ suspMap (2 + m) h
      projects = Bracket.lift

    module Suspended (b : S₊∙ (2 + m) →∙ S₊∙ (suc n)) (suspension : suspMap (suc m) b ≡ h) where
      private
        module Precomposition = Pre.With.At b S
        K = π'Gr (2 + m) S
        module R = GroupStr (snd K)

      abstract
        slide : ∣ two ∘∙ h ∣₂ ≡ (∣ h ∣₂ R.· ∣ h ∣₂)
        slide = cong (λ z → ∣ two ∘∙ z ∣₂) (sym suspension)
          ∙ IsGroupHom.pres· (snd Precomposition.by) ∣ idfun∙ S ∣₂ ∣ idfun∙ S ∣₂
          ∙ cong₂ R._·_ mark mark
          where
          mark : ∣ idfun∙ S ∘∙ suspMap (suc m) b ∣₂ ≡ ∣ h ∣₂
          mark = cong ∣_∣₂ (∘∙-idʳ _ ∙ suspension)

        right : (∣ h ∣₂ R.· ∣ h ∣₂) ≡ 1π' (3 + m) → PT.∥ Right ∥₁
        right p = Iso.fun ST.PathIdTrunc₀Iso
          (cong ∣_∣₂ (∘∙-assoc a two h)
            ∙ cong (fst (π'∘∙Hom (2 + m) a)) (slide ∙ p)
            ∙ IsGroupHom.pres1 (snd (π'∘∙Hom (2 + m) a)))

    module Character {L : Pointed₀} (q : X →∙ L) where
      Y = fiber∙ q
      forget : Y →∙ X
      forget = fst , refl

      Obstruction : Type₀
      Obstruction = (x : π' (2 + n) Y) →
        fst (π'∘∙Hom (suc n) forget) x ≡ ∣ u ∘∙ a ∣₂ →
        Twice {Y} x ≡ 1π' (2 + n) → ⊥

      abstract
        detects : Obstruction → (p : Left) → q ∘∙ (extension p ∘∙ T) ≡ const∙ _ _ → ⊥
        detects obs p null = obs ∣ V.pointed-lift ∘∙ M.quotient ∣₂
          (cong ∣_∣₂ (sym (∘∙-assoc forget V.pointed-lift M.quotient)
            ∙ cong (_∘∙ M.quotient) V.lift-square ∙ restricts p))
          (moore-period V.pointed-lift)
          where
          module V = PointedLift q (extension p ∘∙ T) null
