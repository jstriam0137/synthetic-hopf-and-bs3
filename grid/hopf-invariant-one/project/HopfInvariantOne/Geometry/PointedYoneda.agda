{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PointedYoneda where

-- Recover a pointed equivalence from an untruncated natural mapping
-- isomorphism. Naturality is an explicit input and is used in both
-- inverse laws; a bare family of mapping isomorphisms is insufficient.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma

module Construction {ℓ : Level} (S T : Pointed ℓ)
  (mapping : (Z : Pointed ℓ) → Iso (T →∙ Z) (S →∙ Z))
  (natural : {Z W : Pointed ℓ} (v : Z →∙ W) (u : T →∙ Z)
    → Iso.fun (mapping W) (v ∘∙ u) ≡ v ∘∙ Iso.fun (mapping Z) u) where

  forward : S →∙ T
  forward = Iso.fun (mapping T) (idfun∙ T)

  backward : T →∙ S
  backward = Iso.inv (mapping S) (idfun∙ S)

  represents : {Z : Pointed ℓ} (u : T →∙ Z)
    → Iso.fun (mapping Z) u ≡ u ∘∙ forward
  represents {Z} u = cong (Iso.fun (mapping Z)) (sym (∘∙-idˡ u))
    ∙ natural u (idfun∙ T)

  backward-forward : backward ∘∙ forward ≡ idfun∙ S
  backward-forward = sym (represents backward) ∙ Iso.sec (mapping S) (idfun∙ S)

  private
    after-mapping : Iso.fun (mapping T) (forward ∘∙ backward)
      ≡ Iso.fun (mapping T) (idfun∙ T)
    after-mapping = natural forward backward
      ∙ cong (forward ∘∙_) (Iso.sec (mapping S) (idfun∙ S))
      ∙ ∘∙-idˡ forward

  forward-backward : forward ∘∙ backward ≡ idfun∙ T
  forward-backward = sym (Iso.ret (mapping T) (forward ∘∙ backward))
    ∙ cong (Iso.inv (mapping T)) after-mapping ∙ Iso.ret (mapping T) (idfun∙ T)

  pointedIso : Iso (typ S) (typ T)
  pointedIso .Iso.fun = forward .fst
  pointedIso .Iso.inv = backward .fst
  pointedIso .Iso.sec = funExt⁻ (cong fst forward-backward)
  pointedIso .Iso.ret = funExt⁻ (cong fst backward-forward)

  equivalence : S ≃∙ T
  equivalence = isoToEquiv pointedIso , forward .snd

  inverse-represents : {Z : Pointed ℓ} (v : S →∙ Z)
    → Iso.inv (mapping Z) v ≡ v ∘∙ backward
  inverse-represents {Z} v =
    cong (Iso.inv (mapping Z))
      (sym (natural v backward
        ∙ cong (v ∘∙_) (Iso.sec (mapping S) (idfun∙ S))
        ∙ ∘∙-idˡ v))
    ∙ Iso.ret (mapping Z) (v ∘∙ backward)

  compare : {S' T' : Pointed ℓ}
    (mapping' : (Z : Pointed ℓ) → Iso (T' →∙ Z) (S' →∙ Z))
    (a : S →∙ S') (b : T →∙ T')
    (compatible : (Z : Pointed ℓ) (u : T' →∙ Z)
      → Iso.fun (mapping Z) (u ∘∙ b) ≡ Iso.fun (mapping' Z) u ∘∙ a)
    → b ∘∙ forward ≡ Iso.fun (mapping' T') (idfun∙ T') ∘∙ a
  compare {T' = T'} mapping' a b compatible =
    sym (represents b)
    ∙ cong (Iso.fun (mapping T')) (sym (∘∙-idʳ b))
    ∙ compatible T' (idfun∙ T')
