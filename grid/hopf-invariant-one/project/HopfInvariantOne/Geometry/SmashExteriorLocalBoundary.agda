{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorLocalBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.SmashPushoutProduct as Prod
import HopfInvariantOne.Geometry.IteratedCofiberInterchange as Order

private
  compose : ∀ {ℓ} {A B C : Type ℓ} (f : B → C) (g : A → B)
    → suspFun∙ f ∘∙ suspFun∙ g ≡ suspFun∙ (λ x → f (g x))
  compose f g = sym (ΣPathP (suspFunComp f g , rUnit refl))

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module P = Prod.Construction f g
  module O = Order.Construction ((f ⋀→∙ idfun∙ B) .fst) ((idfun∙ A ⋀→∙ g) .fst)
    ((idfun∙ A′ ⋀→∙ g) .fst) ((f ⋀→∙ idfun∙ B′) .fst)
    (λ x t → Grid.smash-square f g (~ t) .fst x)

  middle = cofib ((f ⋀→∙ idfun∙ B) .fst)
  collapse : O.First.P → middle
  collapse (inl x) = inr x
  collapse (inr x) = inl tt
  collapse (push x t) = push x (~ t)
  same : (x : O.First.P) → O.second-collapse x ≡ collapse x
  same (inl x) = refl
  same (inr x) = refl
  same (push x t) = refl

  factor : O.First.P → typ (cofib∙ (f .fst) ⋀∙ B)
  factor x = P.AtB.forward .fst (collapse x)

  Form : (O.First.P → typ (A′ ⋀∙ B′)) → Type ℓ
  Form a = Σ[ e ∈ (cofib∙ a ≃∙ P.Target) ]
    (P.right-boundary ∘∙ ≃∙map e ≡ suspFun∙ factor ∘∙ Cof.connecting∙ a)

  private
    first = P.horizontal-forward
    second = ≃∙map O.second-order
    δ = Cof.connecting∙ O.First.attachment
    rel = Cof.connecting∙ O.Second.relative
    up = suspFun∙ (P.AtB.forward .fst)
    across = suspFun∙ O.second-collapse

  form : Form O.First.attachment
  form .fst = compEquiv∙ O.second-order P.horizontal-first
  form .snd =
    sym (∘∙-assoc P.right-boundary first second)
    ∙ cong (_∘∙ second) P.right-boundary-first
    ∙ ∘∙-assoc up rel second
    ∙ cong (up ∘∙_) O.second-connecting
    ∙ sym (∘∙-assoc up across δ)
    ∙ cong (_∘∙ δ) (compose (P.AtB.forward .fst) O.second-collapse
      ∙ cong suspFun∙ (funExt (λ x → cong (P.AtB.forward .fst) (same x))))

  change : (a : O.First.P → typ (A′ ⋀∙ B′)) → ((x : O.First.P) → a x ≡ O.First.attachment x) → Form a
  change a h = subst Form (sym (funExt h)) form
