{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.PathFibration where

-- The actual based-path fibration.  Its total space contracts by the
-- given path, and the bottom of its EM section tower is identified
-- with EM itself by evaluation.  The tower's upper end is contractible.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
  using (EM; EM∙; 0ₖ)
import HopfInvariantOne.Serre.MappingTower as Mapping

module Construction {ℓB ℓG : Level} (B : Pointed ℓB)
  (G : AbGroup ℓG) (N : ℕ) where

  PathFiber : typ B → Type ℓB
  PathFiber b = pt B ≡ b

  Total : Type ℓB
  Total = Σ[ b ∈ typ B ] PathFiber b

  total-contractible : isContr Total
  total-contractible .fst = pt B , refl
  total-contractible .snd (b , p) i = p i , λ j → p (i ∧ j)

  module Tower = Mapping.Construction (typ B) PathFiber G N
  open Tower public using (Stage; step; Layer; layer-equivalence;
    layer-truncated; terminal-stage-contractible)

  total-mapping-iso : Iso (typ Tower.TotalMapping) (EM G N)
  total-mapping-iso .Iso.fun f = f (pt B , refl)
  total-mapping-iso .Iso.inv a _ = a
  total-mapping-iso .Iso.sec a = refl
  total-mapping-iso .Iso.ret f = funExt λ x → cong f (total-contractible .snd x)

  total-mapping-equivalence : Tower.TotalMapping ≃∙ EM∙ G N
  total-mapping-equivalence = isoToEquiv total-mapping-iso , refl

  first-stage-iso : Iso (typ (Stage 0)) (EM G N)
  first-stage-iso = compIso Tower.first-stage-total-iso total-mapping-iso

  first-stage-equivalence : Stage 0 ≃∙ EM∙ G N
  first-stage-equivalence = isoToEquiv first-stage-iso , refl

  first-stage-computation : (s : typ (Stage 0))
    → first-stage-iso .Iso.fun s ≡ s (pt B) .fst refl
  first-stage-computation s = refl
