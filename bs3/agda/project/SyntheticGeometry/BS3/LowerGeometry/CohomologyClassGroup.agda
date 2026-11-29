{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup where

-- The carrier is literally the set truncation of maps into the loop
-- space.  Products, inverses and every restriction map retain that
-- presentation, so the word witnesses require no coordinate change.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base hiding (group)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base using (AbGroup; Group→AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (isCommΩEM)

module Maps {ℓX ℓZ : Level} (X : Type ℓX) (Z : Pointed ℓZ) where
  Classes : Type (ℓ-max ℓX ℓZ)
  Classes = ST.∥ (X → pt Z ≡ pt Z) ∥₂
  unit : Classes
  unit = ST.∣ (λ _ → refl) ∣₂
  product : Classes → Classes → Classes
  product = ST.rec2 ST.squash₂ (λ f g → ST.∣ (λ x → f x ∙ g x) ∣₂)
  inverse : Classes → Classes
  inverse = ST.map (λ f x → sym (f x))
  private
    associative : (a b c : Classes) → product a (product b c) ≡ product (product a b) c
    associative = ST.elim3 (λ _ _ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f g h → cong ST.∣_∣₂ (funExt (λ x → assoc (f x) (g x) (h x))))
    right-unit : (a : Classes) → product a unit ≡ a
    right-unit = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ST.∣_∣₂ (funExt (λ x → sym (rUnit (f x)))))
    left-unit : (a : Classes) → product unit a ≡ a
    left-unit = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ST.∣_∣₂ (funExt (λ x → sym (lUnit (f x)))))
    right-inverse : (a : Classes) → product a (inverse a) ≡ unit
    right-inverse = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ST.∣_∣₂ (funExt (λ x → rCancel (f x))))
    left-inverse : (a : Classes) → product (inverse a) a ≡ unit
    left-inverse = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ST.∣_∣₂ (funExt (λ x → lCancel (f x))))
  group : Group (ℓ-max ℓX ℓZ)
  group = makeGroup unit product inverse ST.squash₂ associative
    right-unit left-unit right-inverse left-inverse
  abelian : ((p q : pt Z ≡ pt Z) → p ∙ q ≡ q ∙ p) → AbGroup (ℓ-max ℓX ℓZ)
  abelian commute = Group→AbGroup group
    (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f g → cong ST.∣_∣₂ (funExt (λ x → commute (f x) (g x)))))

pull : ∀ {ℓX ℓY ℓZ} {X : Type ℓX} {Y : Type ℓY}
  (u : X → Y) (Z : Pointed ℓZ) → GroupHom (Maps.group Y Z) (Maps.group X Z)
pull u Z = ST.map (λ f x → f (u x)) , makeIsGroupHom
  (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _)) (λ f g → refl))

pull-composes : ∀ {ℓX ℓY ℓT ℓZ} {X : Type ℓX} {Y : Type ℓY} {T : Type ℓT}
  (u : X → Y) (v : Y → T) (Z : Pointed ℓZ) (a : Maps.Classes T Z)
  → pull u Z .fst (pull v Z .fst a) ≡ pull (λ x → v (u x)) Z .fst a
pull-composes u v Z = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

second : ∀ {ℓX ℓA} (X : Type ℓX) (A : AbGroup ℓA) → AbGroup (ℓ-max ℓX ℓA)
second X A = Maps.abelian X (EM∙ A 3) (isCommΩEM {G = A} 2)
