{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.RawCofiberCounitNaturality where

-- Full cone-glue naturality for both elementary strict arrow squares:
-- postcomposition and precomposition.  The raw loop map is plain cong;
-- its comparison with the actual library loop map is an equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.CofiberCounit
  using (cofiber-extension; cofiber-extension∙; adjoint-postcompose)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)
import HopfInvariantOne.Geometry.CofiberFunctor as Functor
import HopfInvariantOne.Geometry.CoherentCofiberCounit as Coherent

private
  variable
    ℓ : Level

module RawArrow (A : Pointed ℓ) {B : Type ℓ} (f : typ A → B) where

  raw-loop : typ (Ω A) → (f (pt A) ≡ f (pt A))
  raw-loop = cong f

  universal : cofib∙ raw-loop →∙ Ω (cofib∙ f)
  universal = Coherent.RawCone.loop-cone∙ (pt A) f (inl tt) inr push

  omega : Susp∙ (cofib raw-loop) →∙ cofib∙ f
  omega = Iso.fun ΩSuspAdjointIso universal

  library-comparison : cofib∙ (Ω→ (f , refl) .fst) ≃∙ cofib∙ raw-loop
  library-comparison = Functor.ArrowHomotopy.cofiber-equivalence∙
    (Ω→ (f , refl) .fst) raw-loop (λ α → sym (rUnit (cong f α)))

  library-comparison-map : ≃∙map library-comparison
    ≡ Coherent.StrictArrow.loop-comparison A B f
  library-comparison-map = refl

  library-omega : Coherent.StrictArrow.omega A B f
    ≡ omega ∘∙ suspFun∙ (≃∙map library-comparison .fst)
  library-omega = sym (adjoint-precompose universal (≃∙map library-comparison))

module Postcompose (A : Pointed ℓ) {B C : Type ℓ}
  (f : typ A → B) (b : B → C) where

  private
    module F = RawArrow A f
    module G = RawArrow A (b ∘ f)

  cofiber-post : cofib∙ f →∙ cofib∙ (b ∘ f)
  cofiber-post = cofiber-extension∙ f (inl tt) (λ y → inr (b y)) push

  loop-cofiber-post : cofib∙ F.raw-loop →∙ cofib∙ G.raw-loop
  loop-cofiber-post = cofiber-extension∙ F.raw-loop (inl tt) (λ β → inr (cong b β)) push

  loop-natural : Ω→ cofiber-post ∘∙ F.universal
    ≡ G.universal ∘∙ loop-cofiber-post
  loop-natural =
    Coherent.RawNaturality.loop-natural∙ (pt A) f (inl tt) inr push (cofiber-post .fst)
    ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ { (inl tt) → refl ; (inr β) → refl ; (push α t) → refl })

  omega-natural : cofiber-post ∘∙ F.omega
    ≡ G.omega ∘∙ suspFun∙ (loop-cofiber-post .fst)
  omega-natural = adjoint-postcompose F.universal cofiber-post
    ∙ cong (Iso.fun ΩSuspAdjointIso) loop-natural
    ∙ sym (adjoint-precompose G.universal loop-cofiber-post)

module Precompose (A : Pointed ℓ) {B C : Type ℓ}
  (a : typ A → B) (f : B → C) where

  private
    module F = RawArrow A (f ∘ a)
    module G = RawArrow (B , a (pt A)) f

  cofiber-pre : cofib∙ (f ∘ a) →∙ cofib∙ f
  cofiber-pre = cofiber-extension∙ (f ∘ a) (inl tt) inr (λ x → push (a x))

  loop-cofiber-pre : cofib∙ F.raw-loop →∙ cofib∙ G.raw-loop
  loop-cofiber-pre = cofiber-extension∙ F.raw-loop (inl tt) inr (λ α → push (cong a α))

  loop-natural : Ω→ cofiber-pre ∘∙ F.universal
    ≡ G.universal ∘∙ loop-cofiber-pre
  loop-natural =
    Coherent.RawNaturality.loop-natural∙ (pt A) (f ∘ a) (inl tt) inr push (cofiber-pre .fst)
    ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ { (inl tt) → refl ; (inr β) → refl ; (push α t) → refl })

  omega-natural : cofiber-pre ∘∙ F.omega
    ≡ G.omega ∘∙ suspFun∙ (loop-cofiber-pre .fst)
  omega-natural = adjoint-postcompose F.universal cofiber-pre
    ∙ cong (Iso.fun ΩSuspAdjointIso) loop-natural
    ∙ sym (adjoint-precompose G.universal loop-cofiber-pre)
