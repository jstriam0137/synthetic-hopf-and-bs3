{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseProjectionChange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)

-- Renormalize a selected summand before specializing to a staircase.
module At {ℓ : Level} {E O V L U S : Pointed ℓ}
  (d : E ≃∙ O) (v : E →∙ V) (raw : L →∙ E) (old : L →∙ O)
  (square : old ≡ ≃∙map d ∘∙ raw) (delta : U →∙ Susp∙ (typ L)) (cell : S →∙ U) where
  z = v ∘∙ raw
  change = v ∘∙ ≃∙map (invEquiv∙ d)
  private
    projection : change ∘∙ old ≡ z
    projection = cong (change ∘∙_) square ∙ sym (∘∙-assoc change (≃∙map d) raw)
      ∙ cong (_∘∙ raw) (∘∙-assoc v (≃∙map (invEquiv∙ d)) (≃∙map d)
        ∙ cong (v ∘∙_) (≃∙→ret/sec∙ d .fst) ∙ ∘∙-idˡ v)
    suspended : suspFun∙ (z .fst) ≡ suspFun∙ (change .fst) ∘∙ suspFun∙ (old .fst)
    suspended = cong (λ m → suspFun∙ (m .fst)) (sym projection) ∙ ΣPathP (suspFunComp (change .fst) (old .fst) , rUnit refl)
  before = (suspFun∙ (old .fst) ∘∙ delta) ∘∙ cell
  after = (suspFun∙ (z .fst) ∘∙ delta) ∘∙ cell
  abstract
    mapped : after ≡ suspFun∙ (change .fst) ∘∙ before
    mapped = cong (λ m → (m ∘∙ delta) ∘∙ cell) suspended
      ∙ cong (_∘∙ cell) (∘∙-assoc (suspFun∙ (change .fst)) (suspFun∙ (old .fst)) delta)
      ∙ ∘∙-assoc (suspFun∙ (change .fst)) (suspFun∙ (old .fst) ∘∙ delta) cell
    absent : before ≡ const∙ _ _ → after ≡ const∙ _ _
    absent n = mapped ∙ cong (suspFun∙ (change .fst) ∘∙_) n ∙ ΣPathP (refl , sym (rUnit refl))
