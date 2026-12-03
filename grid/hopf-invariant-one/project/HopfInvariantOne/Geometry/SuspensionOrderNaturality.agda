{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SuspensionOrderNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.Susp.Properties using (toSusp)
import HopfInvariantOne.Geometry.ConnectingSuspensionOrder as O

module Strict {ℓ : Level} (X : Pointed ℓ) (Y : Type ℓ) (f : typ X → Y) where
  Y∙ : Pointed ℓ
  Y∙ = Y , f (pt X)
  SX = Susp∙ (typ X)
  module P = O.Order X
  module Q = O.Order Y∙
  module F = O.Strict SX (Susp Y) (suspFun f)
  private
    η = toSusp X
    k = suspFun∙ (suspFun η)
    sf = suspFun f
    ss = suspFun∙ sf
    loops : (x : typ X) → cong sf (η x) ≡ toSusp Y∙ (f x)
    loops x = cong-∙ sf (merid x) (sym (merid (pt X)))
    inner : (z : Susp (typ X)) → suspFun (cong sf) (suspFun η z)
      ≡ suspFun (toSusp Y∙) (sf z)
    inner north = refl
    inner south = refl
    inner (merid x t) i = merid (loops x i) t
    outer : (z : Susp (Susp (typ X))) → suspFun (suspFun (cong sf)) (k .fst z)
      ≡ suspFun (suspFun (toSusp Y∙)) (ss .fst z)
    outer north = refl
    outer south = refl
    outer (merid x t) i = merid (inner x i) t

  natural : ss ∘∙ P.change ≡ Q.change ∘∙ ss
  natural = sym (∘∙-assoc ss F.L.suspended-factor k)
    ∙ cong (_∘∙ k) F.natural
    ∙ ΣPathP (funExt (λ z → cong (F.R.suspended-factor .fst) (outer z)) , refl)

natural : ∀ {ℓ} {X Y : Pointed ℓ} (f : X →∙ Y) →
  suspFun∙ (suspFun (f .fst)) ∘∙ O.Order.change X
   ≡ O.Order.change Y ∘∙ suspFun∙ (suspFun (f .fst))
natural {X = X} {Y} = →∙J
  (λ y f → suspFun∙ (suspFun (f .fst)) ∘∙ O.Order.change X
   ≡ O.Order.change (typ Y , y) ∘∙ suspFun∙ (suspFun (f .fst)))
  (Strict.natural X (typ Y))
