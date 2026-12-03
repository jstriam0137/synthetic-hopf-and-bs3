{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.GroupedScalarCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Relation.Nullary using (yes; no; Dec; ¬_; Discrete→isSet)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; trivGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coords
import HopfInvariantOne.Algebra.DependentDirectSumGrouping as Group

module At (I : Type₀) (J : I → Type₀) (i-fin : isFinSet I) (j-fin : ∀ i → isFinSet (J i)) where
  finite = isFinSetΣ (I , i-fin) (λ i → J i , j-fin i)
  module C = Coords.Canonical (Σ I J) (isFinSet→Discrete finite) Scalars
  module L (i : I) = Coords.Canonical (J i) (isFinSet→Discrete (j-fin i)) Scalars
  module G = Group.At I J (λ _ _ → Scalars)
  private
    read : ∀ j → AbGroupHom G.Flat.Total Scalars
    read j = (λ x → C.forward .fst x j) , makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (C.forward .snd) x y) j
    local-read : ∀ i j → AbGroupHom (G.Fiber.Total i) Scalars
    local-read i j = (λ x → L.forward i .fst x j) , makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (L.forward i .snd) x y) j
    fiber-injective : ∀ i (u v : J i) → Path (Σ I J) (i , u) (i , v) → u ≡ v
    fiber-injective i u v p = sym (substRefl {B = J} u)
      ∙ cong (λ q → subst J q u) (Discrete→isSet (isFinSet→Discrete i-fin) i i refl (cong fst p)) ∙ fromPathP (congP (λ _ → snd) p)
    same-axis : ∀ i u v b → C.forward .fst (G.row i .fst (G.Fiber.basis i u .fst b)) (i , v)
      ≡ L.forward i .fst (G.Fiber.basis i u .fst b) v
    same-axis i u v b = decide (isFinSet→Discrete (j-fin i) u v)
      where
      decide : Dec (u ≡ v) → C.forward .fst (G.row i .fst (G.Fiber.basis i u .fst b)) (i , v)
        ≡ L.forward i .fst (G.Fiber.basis i u .fst b) v
      decide (yes e) = C.coordinate-same _ _ (cong (i ,_) e) b ∙ sym (L.coordinate-same i _ _ e b)
      decide (no ne) = C.basis-off-diagonal _ _ (λ p → ne (fiber-injective i u v p)) b ∙ sym (L.basis-off-diagonal i u v ne b)
  same : ∀ i j x → C.forward .fst (G.row i .fst x) (i , j) ≡ L.forward i .fst x j
  same i j = G.Fiber.hom-agreement i Scalars (compGroupHom (G.row i) (read (i , j))) (local-read i j) (λ u b → same-axis i u j b)
  off : ∀ i k → ¬ (i ≡ k) → ∀ j x → C.forward .fst (G.row i .fst x) (k , j) ≡ false
  off i k ne j = G.Fiber.hom-agreement i Scalars (compGroupHom (G.row i) (read (k , j))) trivGroupHom
    (λ u b → C.basis-off-diagonal (i , u) (k , j) (λ p → ne (cong fst p)) b)
