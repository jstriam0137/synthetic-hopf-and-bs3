{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.MappingLayers where

-- Identification of the actual positive-degree Whitehead layers with
-- EM types of fiber cohomology.  The layer, its top group, and the EM
-- equivalence are all constructed; no layer-identification field is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead
import HopfInvariantOne.Serre.WhiteheadLayerGroups as LayerGroups
import HopfInvariantOne.Serre.MappingLoops as Loops
import HopfInvariantOne.Serre.MappingTower as Mapping
import HopfInvariantOne.Serre.EMCharacterization as Characterization

module Construction {ℓF ℓG : Level} (F : Type ℓF) (G : AbGroup ℓG) (n k : ℕ) where

  module M = Loops.Construction F G
  module W = Whitehead.Construction (M.Mapping (2 + n + k))
  module L = LayerGroups.Construction (M.Mapping (2 + n + k))

  Coefficient : AbGroup (ℓ-max ℓF ℓG)
  Coefficient = coHomGr k G F

  top-group-equivalence : GroupEquiv (AbGroup→Group Coefficient) (πGr n (W.Layer (2 + n)))
  top-group-equivalence = compGroupEquiv
    (invGroupEquiv (M.homotopy-cohomology-group-equivalence (suc n) k))
    (L.layer-group-equivalence n)

  layer-equivalence : EM∙ Coefficient (suc n) ≃∙ W.Layer (2 + n)
  layer-equivalence = Characterization.characterize Coefficient n (W.Layer (2 + n))
    (W.layer-connected (2 + n)) (W.layer-truncated (2 + n)) top-group-equivalence

module Family {ℓB ℓF ℓG : Level} (B : Type ℓB)
  (F : B → Type ℓF) (G : AbGroup ℓG) (n k : ℕ) where

  module Pointwise (b : B) = Construction (F b) G n k
  module Tower = Mapping.Construction B F G (2 + n + k)

  Coefficient : B → AbGroup (ℓ-max ℓF ℓG)
  Coefficient b = coHomGr k G (F b)

  CoefficientSections : Pointed (ℓ-max ℓB (ℓ-max ℓF ℓG))
  CoefficientSections = Πᵘ∙ B (λ b → EM∙ (Coefficient b) (suc n))

  pointwise-sections-equivalence : CoefficientSections ≃∙ Tower.Tower.PointwiseLayers (2 + n)
  pointwise-sections-equivalence =
    equivΠCod (λ b → Pointwise.layer-equivalence b .fst) ,
    funExt (λ b → Pointwise.layer-equivalence b .snd)

  section-layer-equivalence : CoefficientSections ≃∙ Tower.Layer (2 + n)
  section-layer-equivalence = compEquiv∙ pointwise-sections-equivalence
    (invEquiv∙ (Tower.layer-equivalence (2 + n)))
