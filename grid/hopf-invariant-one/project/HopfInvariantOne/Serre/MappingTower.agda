{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.MappingTower where

-- The finite-precision tower underlying synthetic Serre cohomology:
-- take Whitehead covers of the actual fiberwise EM mapping spaces,
-- then take dependent sections over the base.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
  using (EM; EM∙; 0ₖ; hLevelEM)
import HopfInvariantOne.Serre.SectionTower as Section

module Construction {ℓB ℓF ℓG : Level} (B : Type ℓB)
  (F : B → Type ℓF) (G : AbGroup ℓG) (N : ℕ) where

  FiberMapping : B → Pointed (ℓ-max ℓF ℓG)
  FiberMapping b = (F b → EM G N) , (λ _ → 0ₖ N)

  module Tower = Section.Construction FiberMapping
  open Tower public using (Stage; step; projection; Layer; layer-equivalence;
    layer-truncated)

  TotalMapping : Pointed (ℓ-max ℓB (ℓ-max ℓF ℓG))
  TotalMapping = ((Σ[ b ∈ B ] F b) → EM G N) , (λ _ → 0ₖ N)

  sections-total-iso : Iso (typ Tower.Sections) (typ TotalMapping)
  sections-total-iso .Iso.fun f (b , x) = f b x
  sections-total-iso .Iso.inv f b x = f (b , x)
  sections-total-iso .Iso.sec f = refl
  sections-total-iso .Iso.ret f = refl

  sections-total-equivalence : Tower.Sections ≃∙ TotalMapping
  sections-total-equivalence = isoToEquiv sections-total-iso , refl

  first-stage-total-iso : Iso (typ (Stage 0)) (typ TotalMapping)
  first-stage-total-iso = compIso Tower.first-stage-iso sections-total-iso

  first-stage-total-equivalence : Stage 0 ≃∙ TotalMapping
  first-stage-total-equivalence = isoToEquiv first-stage-total-iso , refl

  -- A finite tower suffices for coefficient degree N: every mapping
  -- fiber is an (N+2)-type, so stage N+1 is actually contractible.
  terminal-stage-contractible : isContr (typ (Stage (suc N)))
  terminal-stage-contractible = Tower.stage-contractible (suc N)
    (λ b → isOfHLevelΠ (suc (suc N)) (λ _ → hLevelEM G N))
