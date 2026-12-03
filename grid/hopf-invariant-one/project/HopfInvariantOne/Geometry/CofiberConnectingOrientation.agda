{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberConnectingOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
private
  cancel : ∀ {ℓ} {U V W X : Pointed ℓ} (e : U ≃∙ V) (d : U →∙ W) (q : X →∙ U) →
    (d ∘∙ ≃∙map (invEquiv∙ e)) ∘∙ (≃∙map e ∘∙ q) ≡ d ∘∙ q
  cancel e d q = sym (∘∙-assoc (d ∘∙ back) forward q)
    ∙ cong (_∘∙ q) (∘∙-assoc d back forward
      ∙ cong (d ∘∙_) (≃∙→ret/sec∙ e .fst)
      ∙ ∘∙-idˡ d)
    where
    back = ≃∙map (invEquiv∙ e)
    forward = ≃∙map e

module Transport {ℓ : Level} {U T : Pointed ℓ} {S V M : Type ℓ}
  (attach : S → V) (s : cofib∙ attach ≃∙ U) (e : U ≃∙ T)
  (r : U →∙ Susp∙ M) (d : S → M)
  (boundary : r ∘∙ ≃∙map s ≡ suspFun∙ d ∘∙ Cof.connecting∙ attach) where
  local = r ∘∙ ≃∙map (invEquiv∙ e)
  Form : (S → V) → Type ℓ
  Form a = Σ[ k ∈ (cofib∙ a ≃∙ T) ]
    (local ∘∙ ≃∙map k ≡ suspFun∙ d ∘∙ Cof.connecting∙ a)
  form : Form attach
  form .fst = compEquiv∙ s e
  form .snd = cancel e r (≃∙map s) ∙ boundary
  change : (a : S → V) → ((x : S) → a x ≡ attach x) → Form a
  change a h = subst Form (sym (funExt h)) form

