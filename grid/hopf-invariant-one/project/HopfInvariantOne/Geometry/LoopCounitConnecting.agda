{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopCounitConnecting where

-- Factor the connecting composite for the actual coherent omega through
-- the connecting map of the loop arrow. The other factor depends on
-- the source A only and is given by an explicit suspension square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CoherentCofiberCounit as O
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)

module Universal {ℓ : Level} (A : Pointed ℓ) where
  X = Susp∙ (typ A)
  private
    stem : north ≡ south
    stem = merid (pt A)
    initial : (t : I) → north ≡ stem t
    initial t j = stem (t ∧ j)
  twist-adjunct : Susp (typ (Ω A)) → typ (Ω X)
  twist-adjunct north = refl ∙∙ refl ∙∙ refl
  twist-adjunct south = stem ∙∙ refl ∙∙ sym stem
  twist-adjunct (merid α t) = initial t ∙∙ (λ j → merid (α j) t) ∙∙ sym (initial t)
  adj : Susp∙ (typ (Ω A)) →∙ Ω X
  adj = twist-adjunct , ∙∙lCancel refl
  suspended-factor = Iso.fun ΩSuspAdjointIso adj

  module Strict (B : Type ℓ) (f : typ A → B) where
    module S = O.StrictArrow A B f
    module K = O.RawCone (pt A) f north (λ _ → south) merid
    e = S.loop-comparison
    fΩ = Ω→ S.arrow .fst
    raw-factor : K.loop-cone∙ ≡ adj ∘∙ C.connecting∙ (cong f)
    raw-factor = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ
      { (inl tt) → refl ; (inr β) → refl ; (push α t) → refl })
    private
      s-id : suspFun∙ (idfun (typ (Ω A))) ≡ idfun∙ (Susp∙ (typ (Ω A)))
      s-id = ΣPathP ((funExt λ { north → refl ; south → refl ; (merid α i) → refl }) , refl)
      base-change : C.connecting∙ (cong f) ∘∙ e ≡ C.connecting∙ fΩ
      base-change = C.connecting-natural∙ fΩ (cong f) (idfun _) (idfun _)
        (λ α → sym (rUnit (cong f α)))
        ∙ cong (_∘∙ C.connecting∙ fΩ) s-id ∙ ∘∙-idʳ (C.connecting∙ fΩ)
      factor : S.loop-extension {P = X} (λ _ → south) merid ≡ adj ∘∙ C.connecting∙ fΩ
      factor = cong (_∘∙ e) raw-factor ∙ ∘∙-assoc adj (C.connecting∙ (cong f)) e
        ∙ cong (adj ∘∙_) base-change
    square : C.connecting∙ f ∘∙ S.omega ≡ suspended-factor ∘∙ suspFun∙ (C.connecting fΩ)
    square = C.adjoint-postcompose S.universal-loop-cone (C.connecting∙ f)
      ∙ cong (Iso.fun ΩSuspAdjointIso) (S.loop-extension-evaluation {P = X} (λ _ → south) merid ∙ factor)
      ∙ sym (adjoint-precompose adj (C.connecting∙ fΩ))

square : ∀ {ℓ} {A B : Pointed ℓ} (f : A →∙ B)
  → C.connecting∙ (f .fst) ∘∙ O.PointedArrow.omega f
    ≡ Universal.suspended-factor A ∘∙ suspFun∙ (C.connecting (Ω→ f .fst))
square {A = A} {B = B} = →∙J
  (λ b f → C.connecting∙ (f .fst) ∘∙ O.PointedArrow.omega f
    ≡ Universal.suspended-factor A ∘∙ suspFun∙ (C.connecting (Ω→ f .fst)))
  λ f → cong (λ s → C.connecting∙ f ∘∙ O.CounitData.omega s)
    (JRefl (λ b p → O.CounitData {A = A} {B = typ B , b} (f , p))
      (O.strictCounitData A (typ B) f)) ∙ Universal.Strict.square A (typ B) f
