{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianNativeCofiberAcyclic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt; isContrUnit)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; cofib)
open import Cubical.HITs.Pushout.Properties using (pushoutSwitchEquiv; PushoutAlongEquiv)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
import HopfInvariantOne.Geometry.IteratedCofiberInterchange as Swap
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Continuation.CartesianSmashLatching as Strict
import HopfInvariantOne.Continuation.CartesianCofiberIncidence as Cart
import HopfInvariantOne.Continuation.NullQuotientCofiberMap as Normalize
import HopfInvariantOne.Continuation.SmashAmbientQuotientNull as Null
open import HopfInvariantOne.Continuation.StrictSmashMappingChart using (fast)

private
  cofiber-of-equiv : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) → isContr (cofib (e .fst))
  cofiber-of-equiv e = isOfHLevelRespectEquiv 0
    (invEquiv (compEquiv pushoutSwitchEquiv (isoToEquiv (PushoutAlongEquiv e (λ _ → tt))))) isContrUnit

module StrictMaps {ℓ : Level} {A C : Pointed ℓ} {B D : Type ℓ}
  (f : typ A → B) (g : typ C → D) where
  module N = Cart.Native {A = A} {C = C} (f , refl) (g , refl)
  module S = Strict.At {A = A} {C = C} f g
  private
    module X = N.X
    B∙ : Pointed ℓ
    B∙ = B , f (pt A)
    D∙ : Pointed ℓ
    D∙ = D , g (pt C)
    α = fast {A = A} {C = C} (λ a → a) g
    β = fast {A = A} {C = C} f (λ z → z)
    L : I → Type ℓ
    L i = Pushout (α i .fst) (β i .fst)
    embed : (i : I) → X.Latch → L i
    embed i (inl z) = inl (inr z)
    embed i (inr z) = inr (inr z)
    embed i (push z j) = push (inr z) j
    end₀ : embed i0 ≡ N.latching
    end₀ = funExt λ { (inl (_ , _)) → refl ; (inr (_ , _)) → refl ; (push (_ , _) _) → refl }
    end₁ : embed i1 ≡ S.pure-latch
    end₁ = funExt λ { (inl _) → refl ; (inr _) → refl ; (push _ _) → refl }
    pure-agrees : (x : X.Latch) → inr (X.attach x) ≡ S.attach (S.pure-latch x)
    pure-agrees (inl _) = refl
    pure-agrees (inr _) = refl
    pure-agrees (push _ _) = refl
    module Fast = Swap.Construction X.attach S.pure-latch inr S.attach pure-agrees
    module Actual = Swap.Construction X.attach N.latching inr (N.S.attachment .fst) N.quotient-square
    fast-computes : Fast.Second.relative ≡ S.pure-total .fst
    fast-computes = funExt λ { (inl tt) → refl ; (inr _) → refl
      ; (push (inl z) i) → λ t → rUnit (push (inl (inr z))) (~ t) i
      ; (push (inr z) i) → λ t → rUnit (push (inr (inr z))) (~ t) i
      ; (push (push z j) i) → λ t → rUnit (push (push (inr z) j)) (~ t) i }
    z : cofib {B = B∙ ⋀ D∙} inr
    z = inr (inl tt)
    null = Null.At.null B∙ D∙
    module F = Normalize.At S.pure-latch inr z null X.attach
    module U = Normalize.At N.latching inr z null X.attach
    module Across (i : I) = Normalize.At (embed i) inr z null X.attach
    fst-path : cofib Fast.First.relative ≡ cofib Actual.First.relative
    fst-path = cong cofib (F.normalizes S.attach (λ a → sym (pure-agrees a)))
      ∙ cong (λ q → cofib (Normalize.At.normal q inr z null X.attach)) (sym end₁)
      ∙ (λ i → cofib (Across.normal (~ i)))
      ∙ cong (λ q → cofib (Normalize.At.normal q inr z null X.attach)) end₀
      ∙ sym (cong cofib (U.normalizes (N.S.attachment .fst) (λ a → sym (N.quotient-square a))))
    fast-contractible : isContr (cofib Fast.Second.relative)
    fast-contractible = subst (λ q → isContr (cofib q)) (sym fast-computes)
      (cofiber-of-equiv (S.pure-total .fst , S.pure-is-equiv))

  acyclic : isContr (cofib (N.comparison .fst))
  acyclic = isOfHLevelRespectEquiv 0 (Actual.interchange .fst)
    (subst isContr fst-path (isOfHLevelRespectEquiv 0 (invEquiv (Fast.interchange .fst)) fast-contractible))

acyclic : ∀ {ℓ} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) →
  isContr (cofib (Cart.Native.comparison f g .fst))
acyclic {A = A} {B = B} {C = C} {D = D} =
  →∙J (λ b f → (g : C →∙ D) → isContr (cofib (Cart.Native.comparison f g .fst)))
    λ f → →∙J (λ d g → isContr (cofib (Cart.Native.comparison {A = A} (f , refl) g .fst)))
      (StrictMaps.acyclic {A = A} {C = C} f)
