{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.SectionTower where

-- Dependent sections of actual Whitehead covers.  The layer equivalence
-- below is the explicit fact that dependent products preserve fibers;
-- no spectral-sequence page or convergence property is an input.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead

module Construction {ℓ ℓ' : Level} {X : Type ℓ} (A : X → Pointed ℓ') where

  module W (x : X) = Whitehead.Construction (A x)

  Sections : Pointed (ℓ-max ℓ ℓ')
  Sections = Πᵘ∙ X A

  Stage : ℕ → Pointed (ℓ-max ℓ ℓ')
  Stage q = Πᵘ∙ X (λ x → W.Cover x q)

  step : (q : ℕ) → Stage (suc q) →∙ Stage q
  step q .fst s x = W.step x q .fst (s x)
  step q .snd = refl

  projection : (q : ℕ) → Stage q →∙ Sections
  projection q .fst s x = W.projection x q .fst (s x)
  projection q .snd = refl

  first-stage-iso : Iso (typ (Stage 0)) (typ Sections)
  first-stage-iso .Iso.fun = projection 0 .fst
  first-stage-iso .Iso.inv s x = W.first-cover-iso x .Iso.inv (s x)
  first-stage-iso .Iso.sec s = refl
  first-stage-iso .Iso.ret s = funExt λ x → W.first-cover-iso x .Iso.ret (s x)

  first-stage-equivalence : Stage 0 ≃∙ Sections
  first-stage-equivalence = isoToEquiv first-stage-iso , refl

  stage-contractible : (q : ℕ)
    → ((x : X) → isOfHLevel (suc q) (typ (A x)))
    → isContr (typ (Stage q))
  stage-contractible q hA = isContrΠ λ x → W.cover-contractible x q (hA x)

  Layer : ℕ → Pointed (ℓ-max ℓ ℓ')
  Layer q = fiber∙ (step q)

  PointwiseLayers : ℕ → Pointed (ℓ-max ℓ ℓ')
  PointwiseLayers q = Πᵘ∙ X (λ x → W.Layer x q)

  layer-iso : (q : ℕ) → Iso (typ (Layer q)) (typ (PointwiseLayers q))
  layer-iso q .Iso.fun (s , null) x = s x , λ i → null i x
  layer-iso q .Iso.inv s = (λ x → s x .fst) , (λ i x → s x .snd i)
  layer-iso q .Iso.sec s = refl
  layer-iso q .Iso.ret (s , null) = refl

  layer-equivalence : (q : ℕ) → Layer q ≃∙ PointwiseLayers q
  layer-equivalence q = isoToEquiv (layer-iso q) , refl

  layer-truncated : (q : ℕ) → isOfHLevel (suc q) (typ (Layer q))
  layer-truncated q = isOfHLevelRetractFromIso (suc q) (layer-iso q)
    (isOfHLevelΠ (suc q) λ x → W.layer-truncated x q)

module Reindex {ℓ ℓ' ℓ'' : Level} {X : Type ℓ} {Y : Type ℓ'}
  (A : X → Pointed ℓ'') (f : Y → X) where

  module Source = Construction A
  module Target = Construction (λ y → A (f y))

  reindex : (q : ℕ) → Source.Stage q →∙ Target.Stage q
  reindex q .fst s y = s (f y)
  reindex q .snd = refl

  reindex-step : (q : ℕ)
    → Target.step q ∘∙ reindex (suc q) ≡ reindex q ∘∙ Source.step q
  reindex-step q = refl

  reindex-sections : Source.Sections →∙ Target.Sections
  reindex-sections .fst s y = s (f y)
  reindex-sections .snd = refl

  reindex-projection : (q : ℕ)
    → Target.projection q ∘∙ reindex q
      ≡ reindex-sections ∘∙ Source.projection q
  reindex-projection q = refl
