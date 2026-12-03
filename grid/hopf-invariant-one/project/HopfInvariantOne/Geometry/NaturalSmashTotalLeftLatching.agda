{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalSmashTotalLeftLatching where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashSpecifiedLatchingCollapses as Latching
import HopfInvariantOne.Geometry.SmashPushoutProduct as Product
import HopfInvariantOne.Geometry.NaturalSmashTotalLeftBoundary as Left

module At {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  module L = Left.At f g
  module P = Latching.At f g
  private
    module O = Product.Construction.Orders f g using (second-collapse)
    same : (x : typ L.J.S.P) → L.C₀.collapse x ≡ O.second-collapse x
    same (inl b) = refl
    same (inr c) = refl
    same (push a i) = refl
  native : L.partial ≡ P.S.left .fst
  native = funExt (λ x → cong (L.G.N.S.forward .fst) (same x)) ∙ cong fst P.left
  boundary : L.G.tensor ∘∙ L.J.forward ≡ L.G.D.S.forward ∘∙ (suspFun∙ (P.S.left .fst) ∘∙ Cof.connecting∙ (L.J.S.S.attachment .fst))
  boundary = L.boundary ∙ cong (λ k → L.G.D.S.forward ∘∙ (suspFun∙ k ∘∙ Cof.connecting∙ (L.J.S.S.attachment .fst))) native
