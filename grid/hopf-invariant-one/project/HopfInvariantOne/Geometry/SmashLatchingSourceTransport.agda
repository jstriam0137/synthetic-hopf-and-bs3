{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashLatchingSourceTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as Change

-- Transport one specified cofiber boundary through its latching-domain
-- equivalence. No expansion of the smash charts is needed by this proof.
module At {ℓ : Level} {U P B V : Type ℓ} {Y W : Pointed ℓ}
  (a : U → B) (α : P → B) (flip : U ≃ P) (s : (x : U) → a x ≡ α (flip .fst x))
  (J : cofib∙ α ≃∙ Y) (σ : Susp∙ V ≃∙ W) (τ : Y →∙ W) (ρ : P → V) where
  private
    module E = Change.Construction a α flip (idEquiv B) s
    v = ≃∙map σ
    w = ≃∙map (invEquiv∙ σ)
    j = ≃∙map J
    sw = ≃∙map E.cofiberEquiv
    up = suspFun∙ ρ
    δ = Cof.connecting∙ α
    δa = Cof.connecting∙ a
  source : cofib∙ a ≃∙ Y
  source = compEquiv∙ E.cofiberEquiv J
  partial : U → V
  partial x = ρ (flip .fst x)
  abstract
    bound : τ ∘∙ j ≡ v ∘∙ (up ∘∙ δ) → (w ∘∙ τ) ∘∙ ≃∙map source ≡ suspFun∙ partial ∘∙ δa
    bound given = sym (∘∙-assoc (w ∘∙ τ) j sw) ∙ cong (_∘∙ sw) old ∙ ∘∙-assoc up δ sw
      ∙ cong (up ∘∙_) (Cof.connecting-natural∙ a α (flip .fst) (λ x → x) s)
      ∙ sym (∘∙-assoc up (suspFun∙ (flip .fst)) δa)
      ∙ cong (_∘∙ δa) (sym (ΣPathP (suspFunComp ρ (flip .fst) , rUnit refl)))
      where
      old : (w ∘∙ τ) ∘∙ j ≡ up ∘∙ δ
      old = ∘∙-assoc w τ j ∙ cong (w ∘∙_) given ∙ sym (∘∙-assoc w v (up ∘∙ δ))
        ∙ cong (_∘∙ (up ∘∙ δ)) (≃∙→ret/sec∙ σ .fst) ∙ ∘∙-idʳ (up ∘∙ δ)
