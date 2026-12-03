{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashAdjunctionPureTracks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.SmashMapping as Smash

private
  join : ∀ {ℓ ℓ′} {S : Type ℓ} {T : Type ℓ′} (ev : S → T)
    {s t u : S} (p : s ≡ t) (q : t ≡ u)
    (a : ev s ≡ ev t) (b : ev t ≡ ev u) → cong ev p ≡ a → cong ev q ≡ b → cong ev (p ∙ q) ≡ a ∙ b
  join ev p q a b h k = cong-∙ ev p q ∙ cong₂ _∙_ h k

import HopfInvariantOne.Geometry.SmashCurriedDataPureTracks as Curried
import HopfInvariantOne.Geometry.SmashMapPureSection as Out

module At {ℓ : Level} (A B : Pointed ℓ) (T : Type ℓ) where
  X = A ⋀∙ B
  module AtPoint (z : T) where
    Z : Pointed ℓ
    Z = T , z
    module C = Curried.At A B Z
    d = Smash.curriedDataIso A B Z
    m = Smash.mappingIso A B Z
    e = Smash.adjunctionIso A B Z

    section-at : (u : X →∙ Z) (a : typ A) (b : typ B)
      → cong (λ w → w .fst (inr (a , b))) (Iso.sec e u) ≡ refl
    section-at u a b = join ev (cong (Iso.fun m) p) q refl refl first (Out.At.map-sec A B T u a b) ∙ sym (rUnit refl)
      where
      ev : (X →∙ Z) → T
      ev w = w .fst (inr (a , b))
      y = Iso.inv m u
      p = Iso.sec d y
      q = Iso.sec m u
      first : cong ev (cong (Iso.fun m) p) ≡ refl
      first = C.section-at y a b

    retraction-at : (u : A →∙ (B →∙ Z ∙)) (a : typ A) (b : typ B)
      → cong (λ w → w .fst a .fst b) (Iso.ret e u) ≡ refl
    retraction-at u a b = join ev (cong (Iso.inv d) p) q refl refl refl second ∙ sym (rUnit refl)
      where
      ev : (A →∙ (B →∙ Z ∙)) → T
      ev w = w .fst a .fst b
      p = Iso.ret m (Iso.fun d u)
      q = Iso.ret d u
      second : cong ev q ≡ refl
      second = C.retraction-at u a b
