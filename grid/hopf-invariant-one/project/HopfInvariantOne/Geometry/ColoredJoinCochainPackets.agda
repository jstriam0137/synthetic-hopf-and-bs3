{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCochainPackets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCochain
import HopfInvariantOne.Geometry.ColoredJoinCochainSelected as Selected
import HopfInvariantOne.Geometry.ColoredJoinCochainNull as Null
import HopfInvariantOne.Geometry.CofiberCounit as C

module At (ps : Colors) (s : ℕ) (u : Face ps s) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) where
  f = into (pair s)
  g = step (skeleton ps) s
  q = coordinate ps s u Z φ
  record-at : (v : Face ps s) (z : parameter ps s v) → C.ConeData f Z
  record-at v z = (λ h → value q (cell ps s v z h)) ,
    λ b → null q (attach a b) ∙ cong (value q) (sym (square a b))
    where a = attachment ps s (v , z)
  private
    module One (v : Face ps s) (z : parameter ps s v) where
      a = attachment ps s (v , z)
      named = C.cofiber-map∙ f g (attach a) (cell ps s v z) (square a)
      β : C.cone-to-map f Z (record-at v z) ≡ C.cofiber-extension∙ g (pt Z) (value q) (null q) ∘∙ named
      β = sym (C.extension-after-cofiber-map∙ f g (attach a) (cell ps s v z) (square a) (pt Z) (value q) (null q))
    fold : C.cofiber-extension∙ g (pt Z) (value q) (null q) ≡ on-layer q
    fold = ΣPathP ((funExt λ where
      (inl tt) → refl
      (inr d) → refl
      (push b i) → refl) , refl)
  diagonal : (z : parameter ps s u) → record-at u z ≡ (universal s Z (φ z) , track s Z (φ z))
  diagonal z = isoFunInjective (C.cofiberMappingIso f Z) (record-at u z) (universal s Z (φ z) , track s Z (φ z))
    (One.β u z ∙ Selected.At.component ps s u Z φ z)
  empty-record : C.ConeData f Z
  empty-record = (λ _ → pt Z) , (λ _ → refl)
  private
    empty-map : const∙ _ Z ≡ C.cone-to-map f Z empty-record
    empty-map = ΣPathP ((funExt λ where
      (inl tt) → refl
      (inr d) → refl
      (push b i) → refl) , refl)
  off-diagonal : (v : Face ps s) (z : parameter ps s v) → (u ≡ v → ⊥) → record-at v z ≡ empty-record
  off-diagonal v z neq = isoFunInjective (C.cofiberMappingIso f Z) (record-at v z) empty-record
    (One.β v z ∙ cong (_∘∙ One.named v z) fold ∙ Null.off-diagonal ps s u v z Z φ neq ∙ empty-map)
