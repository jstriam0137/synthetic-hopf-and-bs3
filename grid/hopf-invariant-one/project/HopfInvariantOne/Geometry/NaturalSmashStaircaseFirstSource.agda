{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalSmashStaircaseFirstSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashLatchingSourceTransport as Change
import HopfInvariantOne.Geometry.ProjectedLayerBoundary as Projected
import HopfInvariantOne.Geometry.NaturalSmashTotalLeftLatching as Local

private
  compose : ∀ {ℓ} {X Y Z : Type ℓ} (h : Y → Z) (k : X → Y) → suspFun∙ h ∘∙ suspFun∙ k ≡ suspFun∙ (λ x → h (k x))
  compose h k = sym (ΣPathP (suspFunComp h k , rUnit refl))

module Source {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) {U : Pointed ℓ}
  (a : U →∙ B ⋀∙ D) (flip : typ U ≃ typ (Local.At.L.J.S.P f g))
  (s : (x : typ U) → a .fst x ≡ Local.At.L.J.S.S.attachment f g .fst (flip .fst x)) where
  private
    module N = Local.At f g using (module L; module P; boundary)
    module J = N.L.J using (module S; T; equivalence)
    module T = N.L.G using (module D; tensor)
    module E = Change.At (a .fst) (J.S.S.attachment .fst) flip s J.equivalence T.D.S.equivalence T.tensor (N.P.S.left .fst)
  module G = N.L.G using (bdy)
  open E public using (partial)
  abstract
    source : cofib∙ (a .fst) ≃∙ J.T
    source = E.source
    represents : source ≡ E.source
    represents = refl
    bound : G.bdy ∘∙ ≃∙map source ≡ suspFun∙ partial ∘∙ Cof.connecting∙ (a .fst)
    bound = E.bound N.boundary

module Component {ℓ : Level} {A B X Y P Z : Pointed ℓ} (a : A →∙ B) (d : X →∙ Y) (u : A →∙ X) (v : B →∙ Y)
  (s : (x : typ A) → v .fst (a .fst x) ≡ d .fst (u .fst x)) (q : X →∙ P) (e : P →∙ Z) where
  module K = Projected.At a d u v s q e
  private
    h = suspFun∙ (e .fst)
    t = suspFun∙ (q .fst)
    r = suspFun∙ (u .fst)
    δ = Cof.connecting∙ (d .fst)
    δ' = Cof.connecting∙ (a .fst)
    m = K.cofiber-map
  abstract
    restricts : K.projected ≡ suspFun∙ ((e ∘∙ (q ∘∙ u)) .fst) ∘∙ δ'
    restricts = ∘∙-assoc h (t ∘∙ δ) m ∙ cong (h ∘∙_) (∘∙-assoc t δ m)
      ∙ cong (λ b → h ∘∙ (t ∘∙ b)) (Cof.connecting-natural∙ _ _ (u .fst) (v .fst) s)
      ∙ cong (h ∘∙_) (sym (∘∙-assoc t r δ') ∙ cong (_∘∙ δ') (compose (q .fst) (u .fst)))
      ∙ sym (∘∙-assoc h (suspFun∙ ((q ∘∙ u) .fst)) δ') ∙ cong (_∘∙ δ') (compose (e .fst) ((q ∘∙ u) .fst))

