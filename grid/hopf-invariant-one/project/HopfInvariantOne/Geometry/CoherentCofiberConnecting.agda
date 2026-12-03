{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CoherentCofiberConnecting where

-- Explicit connecting-map formula for the new coherent counit.
-- The double-suspension comparison below is specified by its meridian
-- square; identification with a separately chosen suspension interchange
-- and the suspended counit is a further statement, not assumed here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.CofiberCounit
  using (connecting; connecting∙; connecting-natural; adjoint-as-counit)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)
import HopfInvariantOne.Geometry.CoherentCofiberCounit as Coherent

private
  variable ℓ : Level

module SuspensionComparison (A : Pointed ℓ) where

  private
    module R = Coherent.RawCone (pt A) (idfun (typ A))
      (north {A = typ A}) (λ _ → south) merid

  comparison : Susp (typ (Ω A)) → typ (Ω (Susp∙ (typ A)))
  comparison north = R.loop-apex
  comparison south = R.loop-value refl
  comparison (merid α t) = R.loop-glue α t

  comparison∙ : Susp∙ (typ (Ω A)) →∙ Ω (Susp∙ (typ A))
  comparison∙ = comparison , ∙∙lCancel refl

  double-suspension-comparison : Susp∙ (Susp (typ (Ω A))) →∙ Susp∙ (typ A)
  double-suspension-comparison = Iso.fun ΩSuspAdjointIso comparison∙

module StrictConnecting (A : Pointed ℓ) (B : Type ℓ) (f : typ A → B) where

  module C = Coherent.StrictArrow A B f
  module S = SuspensionComparison A

  loop-factor : C.loop-extension (λ _ → south) merid
    ≡ S.comparison∙ ∘∙ connecting∙ (Ω→ C.arrow .fst)
  loop-factor = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (cong (_∘ C.loop-comparison .fst) raw-factor
     ∙ cong (S.comparison ∘_) (connecting-natural
      (Ω→ C.arrow .fst) (cong f) (idfun _) (idfun _)
      (λ α → sym (rUnit (cong f α))))
     ∙ cong (λ z → S.comparison ∘ z ∘ connecting (Ω→ C.arrow .fst)) susp-id)
    where
    raw-factor : Coherent.RawCone.loop-cone (pt A) f
      (north {A = typ A}) (λ _ → south) merid
      ≡ S.comparison ∘ connecting (cong {x = pt A} {y = pt A} f)
    raw-factor = funExt λ { (inl tt) → refl ; (inr β) → refl ; (push α t) → refl }

    susp-id : suspFun (idfun (typ (Ω A))) ≡ idfun (Susp (typ (Ω A)))
    susp-id = funExt λ { north → refl ; south → refl ; (merid α i) → refl }

  connecting-formula : connecting∙ f ∘∙ C.omega
    ≡ S.double-suspension-comparison ∘∙ suspFun∙ (connecting (Ω→ C.arrow .fst))
  connecting-formula = C.evaluation (λ _ → south) merid
    ∙ sym (adjoint-as-counit (C.loop-extension (λ _ → south) merid))
    ∙ cong (Iso.fun ΩSuspAdjointIso) loop-factor
    ∙ sym (adjoint-precompose S.comparison∙ (connecting∙ (Ω→ C.arrow .fst)))

coherentCounit-refl : (A : Pointed ℓ) (B : Type ℓ) (f : typ A → B)
  → Coherent.coherentCounit {A = A} {B = B , f (pt A)} (f , refl)
    ≡ Coherent.strictCounitData A B f
coherentCounit-refl A B f = JRefl
  (λ b p → Coherent.CounitData {A = A} {B = B , b} (f , p))
  (Coherent.strictCounitData A B f)

connecting-formula : {A B : Pointed ℓ} (f : A →∙ B)
  → connecting∙ (f .fst) ∘∙ Coherent.PointedArrow.omega f
    ≡ SuspensionComparison.double-suspension-comparison A
      ∘∙ suspFun∙ (connecting (Ω→ f .fst))
connecting-formula {A = A} {B = B} = →∙J
  (λ b f → connecting∙ (f .fst) ∘∙ Coherent.PointedArrow.omega f
    ≡ SuspensionComparison.double-suspension-comparison A
      ∘∙ suspFun∙ (connecting (Ω→ f .fst)))
  (λ F → cong (λ c → connecting∙ F ∘∙ Coherent.CounitData.omega c)
    (coherentCounit-refl A (typ B) F)
    ∙ StrictConnecting.connecting-formula A (typ B) F)
