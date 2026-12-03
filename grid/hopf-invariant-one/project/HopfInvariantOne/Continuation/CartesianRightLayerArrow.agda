{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianRightLayerArrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt; tt*; Unit*)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙; cofib; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Continuation.CartesianCofiberChange as Post
import HopfInvariantOne.Continuation.CartesianCofiberDomainChange as Pre

module At {ℓ : Level} {A B C′ C D : Type ℓ} (f : A → B) (h : C′ → C) (g : C → D) where
  private
    ! : {K : Type ℓ} → K → Unit* {ℓ}
    ! _ = tt*
    identity = λ {K : Type ℓ} (a : K) → a
    module A₁ = Post.Change f g identity !
    module A₂ = Pre.Change f (! {cofib h}) identity inr
    lf = Post.Factor.change∙ f identity
    lf′ = Pre.Factor.change∙ f identity
    rg = Post.Factor.change∙ g !
    rg′ = Pre.Factor.change∙ (! {cofib h}) inr
    left : lf′ ∘∙ lf ≡ idfun∙ (cofib∙ f)
    left = ΣPathP ((funExt λ { (inl tt) → refl ; (inr _) → refl ; (push _ _) → refl }) , sym (rUnit refl))
  differential : cofib∙ g →∙ Susp∙ (cofib h)
  differential = suspFun∙ (inr {f = λ (_ : C′) → tt} {g = h}) ∘∙ Cof.connecting∙ g
  from-susp : Susp∙ (cofib h) →∙ cofib∙ (! {cofib h})
  from-susp = Iso.inv (Post.Terminal.susp (! {cofib h})) , refl
  private
    right : rg′ ∘∙ rg ≡ from-susp ∘∙ differential
    right = ΣPathP ((funExt λ { (inl tt) → refl ; (inr _) → refl ; (push _ _) → refl }) ,
      (sym (rUnit refl) ∙ cong (cong (from-susp .fst)) (rUnit (refl {x = north})) ∙ rUnit (cong (from-susp .fst) (differential .snd))))
  tensor = A₂.tensor-map ∘∙ A₁.tensor-map
  abstract
    factors : tensor ≡ idfun∙ (cofib∙ f) ⋀→∙ (from-susp ∘∙ differential)
    factors = sym (⋀→∙-comp lf lf′ rg rg′) ∙ cong₂ _⋀→∙_ left right
