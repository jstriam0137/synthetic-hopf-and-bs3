{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ConnectingSuspensionOrder where

-- The universal one-step factor is the suspension of the actual counit
-- after a source-only double-suspension map. That map is written using
-- the two meridian coordinates; no stable-homotopy sign is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.Susp.Properties using (toSusp)
open import Cubical.Homotopy.Loopspace using (Ω)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.LoopCounitConnecting as O

module Strict {ℓ : Level} (A : Pointed ℓ) (Y : Type ℓ) (f : typ A → Y) where
  B : Pointed ℓ
  B = Y , f (pt A)
  module L = O.Universal A
  module R = O.Universal B
  private
    F = suspFun f
    stem : north ≡ south
    stem = merid (pt A)
    p : (t : I) → north ≡ stem t
    p t j = stem (t ∧ j)

  tracks : (x : Susp (typ (Ω A))) → cong F (L.twist-adjunct x)
    ≡ R.twist-adjunct (suspFun (cong f) x)
  tracks north = cong-∙∙ F (refl {x = north}) refl refl
  tracks south = cong-∙∙ F stem refl (sym stem)
  tracks (merid α t) = cong-∙∙ F (p t) (λ j → merid (α j) t) (sym (p t))

  natural : suspFun∙ f ∘∙ L.suspended-factor
    ≡ R.suspended-factor ∘∙ suspFun∙ (suspFun (cong f))
  natural = ΣPathP ((funExt λ
    { north → refl ; south → refl ; (merid x t) → λ i → tracks x i t }) , refl)

-- This source-only map interchanges the meridian coordinate and the
-- loop of inner meridians. Its rule on a double meridian is explicit.
module Order {ℓ : Level} (X : Pointed ℓ) where
  S = Susp∙ (typ X)
  module U = O.Universal S
  change : Susp∙ (Susp (typ X)) →∙ Susp∙ (Susp (typ X))
  change = U.suspended-factor ∘∙ suspFun∙ (suspFun (toSusp X))

  meridians : (x : typ X) (u v : I)
    → change .fst (merid (merid x u) v) ≡ U.twist-adjunct (merid (toSusp X x) u) v
  meridians x u v = refl

module Factor {ℓ : Level} (A : Pointed ℓ) where
  private
    X = Ω A
    E = C.counit A .fst
    module N = Strict (Susp∙ (typ X)) (typ A) E
    module U = O.Universal A
    triangle : (α : typ X) → cong E (toSusp X α) ≡ α
    triangle α = cong-∙ E (merid α) (sym (merid (pt X))) ∙ sym (rUnit α)

    inner : (s : Susp (typ X)) → suspFun (cong E) (suspFun (toSusp X) s) ≡ s
    inner north = refl
    inner south = refl
    inner (merid α u) i = merid (triangle α i) u

  comparison : suspFun∙ E ∘∙ Order.change X ≡ U.suspended-factor
  comparison = sym (∘∙-assoc (suspFun∙ E) N.L.suspended-factor k)
    ∙ cong (_∘∙ k) N.natural
    ∙ ΣPathP (funExt normalize , sym (lUnit (refl ∙ refl)) ∙ sym (lUnit refl))
    where
    k = suspFun∙ (suspFun (toSusp X))
    normalize : (z : Susp (Susp (typ X))) →
      U.suspended-factor .fst (suspFun (suspFun (cong E)) (suspFun (suspFun (toSusp X)) z))
        ≡ U.suspended-factor .fst z
    normalize north = refl
    normalize south = refl
    normalize (merid s u) i = U.suspended-factor .fst (merid (inner s i) u)
