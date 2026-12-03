{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ExternalCupCoefficientLoop where

-- Stability of an individual column in the external-cup comparison.
-- The right coefficient is an arbitrary space-varying representative.
-- The square starts in scalar degree zero, so it reads the given class
-- itself on the bottom homotopy group of its coefficient factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat
open import Cubical.Algebra.Ring
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1; EM→ΩEM+1∙)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import HopfInvariantOne.Serre.EMCupLoop as Mapping
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) (m : ℕ) (b : Y → EM (Ring→AbGroup R) (suc m)) where
  G = Ring→AbGroup R
  module M = Mapping.Construction Y R
  deg : ℕ → ℕ
  deg p = p +' suc m
  column : (p : ℕ) → EM∙ G p →∙ M.Mapping (deg p)
  column p .fst a y = Cup._⌣ₖ_ {G'' = R} {n = p} {m = suc m} a (b y)
  column zero .snd i y = Cup.0ₖ-⌣ₖ {G'' = R} 0 (suc m) (b y) i
  column (suc zero) .snd = refl
  column (suc (suc p)) .snd = refl
  up : (p : ℕ) → M.Mapping (deg p) →∙ Ω (M.Mapping (deg (suc p)))
  up zero = M.delooping (suc m)
  up (suc p) = M.delooping (deg (suc p))

  read-unit : column 0 .fst (RingStr.1r (R .snd)) ≡ b
  read-unit = funExt λ y → Cup.1ₖ-⌣ₖ {G'' = R} (suc m) (b y)

  commutes : (p : ℕ) → up p ∘∙ column p ≡ Ω→ (column (suc p)) ∘∙ EM→ΩEM+1∙ p
  commutes zero = →∙Homogeneous≡ (isHomogeneousPath _ refl) (funExt λ a →
    (λ j i y → Cup.EM→ΩEM+1-distr⌣ₖ0n {G'' = R} m a (b y) j i) ∙ rUnit _)
  commutes (suc p) = →∙Homogeneous≡ (isHomogeneousPath _ refl) (funExt λ a →
    (λ j i y → Cup.EM→ΩEM+1-distr⌣ₖ {G'' = R} p m a (b y) j i) ∙ rUnit _)
