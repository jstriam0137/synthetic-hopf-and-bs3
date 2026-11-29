{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData where

-- Algebraic data extracted from an actual degree-two class; finite word
-- arguments can consume this interface without any topological choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.EilenbergMacLane1 as EM
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class

record ExtensionData {ℓB : Level} (B : Group ℓB) (ℓE ℓA : Level)
  : Type (ℓ-suc (ℓ-max ℓB (ℓ-max ℓE ℓA))) where
  field
    total : Group ℓE
    coeff : AbGroup ℓA
    vert : GroupHom (AbGroup→Group coeff) total
    proj : GroupHom total B
    fiber-at-unit : (g : total .fst) → proj .fst g ≡ GroupStr.1g (B .snd)
      → Σ[ v ∈ coeff .fst ] vert .fst v ≡ g
    is-central : (v : coeff .fst) (g : total .fst)
      → GroupStr._·_ (total .snd) (vert .fst v) g
        ≡ GroupStr._·_ (total .snd) g (vert .fst v)
    over-unit : (v : coeff .fst) → proj .fst (vert .fst v) ≡ GroupStr.1g (B .snd)
open ExtensionData public

module FromClass {ℓB ℓZ : Level} (B : Group ℓB) (Z : Type ℓZ)
  (level-Z : isOfHLevel 4 Z) (f : EM.EM₁ B → Z) where
  private
    module E = Class.Extension B Z level-Z f using
      (Total; CoefficientAb; vertical; project; kernel-element; central; vertical-projects; module Split)
  bundle : ExtensionData B (ℓ-max ℓB ℓZ) ℓZ
  total bundle = E.Total
  coeff bundle = E.CoefficientAb
  vert bundle = E.vertical
  proj bundle = E.project
  fiber-at-unit bundle = E.kernel-element
  is-central bundle = E.central
  over-unit bundle = E.vertical-projects
  section-to-null : (h : GroupHom B (total bundle))
    → ((g : B .fst) → proj bundle .fst (h .fst g) ≡ g)
    → (x : EM.EM₁ B) → f EM.embase ≡ f x
  section-to-null h right = E.Split.nullhomotopy h right
