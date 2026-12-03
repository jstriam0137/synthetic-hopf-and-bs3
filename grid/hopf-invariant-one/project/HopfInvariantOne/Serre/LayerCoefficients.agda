{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.LayerCoefficients where

-- Actual layer homotopy groups over a simply connected base.  The
-- coefficient family is the actual cohomology family of the fibers;
-- its canonical trivialization is proved by connected elimination.
-- This yields H^p(base; H^q(fiber;G)), before any tensor comparison.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^≃∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; πIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CoefficientTrivialization as Trivialization
import HopfInvariantOne.Serre.MappingLoops as Loops
import HopfInvariantOne.Serre.MappingLayers as Layers

pointed-path-equivalence : {ℓ : Level} {A B : Pointed ℓ} → A ≡ B → A ≃∙ B
pointed-path-equivalence p = pathToEquiv (cong fst p) , fromPathP (cong snd p)

module Construction {ℓB ℓF ℓG : Level} (B : Pointed ℓB)
  (simply-connected : isConnected 3 (typ B))
  (F : typ B → Type ℓF) (G : AbGroup ℓG) (n k : ℕ) where

  module Family = Layers.Family (typ B) F G n k
  module Coefficients = Trivialization.AbGroupCoefficients B simply-connected Family.Coefficient
  module BaseMapping = Loops.Construction (typ B) (Family.Coefficient (pt B))

  fiber-EM-equivalence : (b : typ B)
    → EM∙ (Family.Coefficient b) (suc n) ≃∙ EM∙ (Family.Coefficient (pt B)) (suc n)
  fiber-EM-equivalence b = pointed-path-equivalence
    (cong (λ H → EM∙ H (suc n)) (Coefficients.trivializing-path b))

  coefficient-sections-equivalence : Family.CoefficientSections ≃∙ BaseMapping.Mapping (suc n)
  coefficient-sections-equivalence =
    equivΠCod (λ b → fiber-EM-equivalence b .fst) ,
    funExt (λ b → fiber-EM-equivalence b .snd)

  actual-layer-equivalence : Family.Tower.Layer (2 + n) ≃∙ BaseMapping.Mapping (suc n)
  actual-layer-equivalence = compEquiv∙
    (invEquiv∙ Family.section-layer-equivalence) coefficient-sections-equivalence

  split-degree-equivalence : (p d : ℕ) → p + d ≡ suc n
    → Family.Tower.Layer (2 + n) ≃∙ BaseMapping.Mapping (p + d)
  split-degree-equivalence p d degree = compEquiv∙ actual-layer-equivalence
    (pointed-path-equivalence (cong BaseMapping.Mapping (sym degree)))

  homotopy-cohomology-equivalence : (p d : ℕ) → p + d ≡ suc n
    → π p (Family.Tower.Layer (2 + n)) ≃ coHom d (Family.Coefficient (pt B)) (typ B)
  homotopy-cohomology-equivalence p d degree = compEquiv
    (isoToEquiv (ST.setTruncIso
      (equivToIso (Ω^≃∙ p (split-degree-equivalence p d degree) .fst))))
    (BaseMapping.homotopy-cohomology-equivalence p d)

  homotopy-cohomology-group-equivalence : (p d : ℕ) → suc p + d ≡ suc n
    → GroupEquiv (πGr p (Family.Tower.Layer (2 + n)))
        (AbGroup→Group (coHomGr d (Family.Coefficient (pt B)) (typ B)))
  homotopy-cohomology-group-equivalence p d degree = compGroupEquiv
    (πIso (split-degree-equivalence (suc p) d degree) p)
    (BaseMapping.homotopy-cohomology-group-equivalence p d)
