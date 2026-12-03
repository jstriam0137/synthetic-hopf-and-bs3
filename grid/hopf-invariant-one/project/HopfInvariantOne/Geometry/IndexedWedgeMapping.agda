{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.IndexedWedgeMapping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.Wedge.Base using (⋁gen∙)
open import Cubical.HITs.Pushout.Base using (inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as C

module Family {ℓa ℓb : Level} (A : Type ℓa) (B : A → Pointed ℓb) where
  W = ⋁gen∙ A B
  spine : (a : A) → Σ[ i ∈ A ] typ (B i)
  spine a = a , pt (B a)

  enter : (a : A) → B a →∙ W
  enter a = (λ b → inr (a , b)) , sym (push a)

  module Maps {ℓ : Level} (Z : Pointed ℓ) where
    terms = (a : A) → B a →∙ Z
    cones : Iso terms (C.ConeData spine Z)
    Iso.fun cones u = (λ p → u (fst p) .fst (snd p)) , λ a → sym (u a .snd)
    Iso.inv cones c a = (λ b → c .fst (a , b)) , sym (c .snd a)
    Iso.sec cones c = refl
    Iso.ret cones u = refl

    mapping : Iso terms (W →∙ Z)
    mapping = compIso cones (C.cofiberMappingIso spine Z)

    rec = Iso.fun mapping
    readout : (W →∙ Z) → terms
    readout f a = f ∘∙ enter a

    readout-inverse : (f : W →∙ Z) → readout f ≡ Iso.inv mapping f
    readout-inverse f = funExt λ a → ΣPathP (refl , sym (symDistr (sym (f .snd)) (cong (f .fst) (push a))))

    read-rec : (u : terms) → readout (rec u) ≡ u
    read-rec u = readout-inverse (rec u) ∙ Iso.ret mapping u

    rec-read : (f : W →∙ Z) → rec (readout f) ≡ f
    rec-read f = cong rec (readout-inverse f) ∙ Iso.sec mapping f

    ext : {f g : W →∙ Z} → ((a : A) → f ∘∙ enter a ≡ g ∘∙ enter a) → f ≡ g
    ext {f} {g} p = sym (rec-read f) ∙ cong rec (funExt p) ∙ rec-read g

  rec-after : ∀ {ℓ ℓ'} {Z : Pointed ℓ} {Z' : Pointed ℓ'}
    (d : Z →∙ Z') (u : (a : A) → B a →∙ Z) →
    d ∘∙ Maps.rec Z u ≡ Maps.rec Z' (λ a → d ∘∙ u a)
  rec-after {Z = Z} {Z'} d u = Maps.ext Z' λ a →
    ∘∙-assoc d (Maps.rec Z u) (enter a)
    ∙ cong (d ∘∙_) (funExt⁻ (Maps.read-rec Z u) a)
    ∙ sym (funExt⁻ (Maps.read-rec Z' (λ b → d ∘∙ u b)) a)
