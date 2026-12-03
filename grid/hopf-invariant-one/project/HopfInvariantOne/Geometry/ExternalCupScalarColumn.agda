{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ExternalCupScalarColumn where

-- H⁰ for connected parameter spaces has the constant unit as its
-- basis representative. Its external product is the constant column
-- after the pinned right-unit transport.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat
open import Cubical.Algebra.Ring
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1∙)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import HopfInvariantOne.Serre.EMCupLoop as Map
import HopfInvariantOne.Geometry.IteratedCoefficientSquare as Q
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) where
  G = Ring→AbGroup R
  module M = Map.Construction Y R
  A : ℕ → Pointed₀
  A = EM∙ G
  unit = RingStr.1r (R .snd)
  column : (p : ℕ) → A p →∙ M.Mapping p
  column p .fst a y = a
  column p .snd = refl

  cup-unit : (p : ℕ) (a : EM G p) →
    (λ (_ : Y) → Cup._⌣ₖ_ {G'' = R} {n = p} {m = 0} a unit)
      ≡ (λ y → subst (EM G) (+'-comm zero p) (column p .fst a y))
  cup-unit p a = funExt λ y → Cup.⌣ₖ-1ₖ {G'' = R} p a

  stable : (p : ℕ) → M.delooping p ∘∙ column p ≡ Ω→ (column (suc p)) ∘∙ EM→ΩEM+1∙ p
  stable p = →∙Homogeneous≡ (isHomogeneousPath _ refl) (funExt λ a → rUnit _)

  module D = Q.Diagram A M.Mapping (EM→ΩEM+1∙ {G = G}) M.delooping column stable

  evaluates : (p : ℕ) → Q.lift-map p (column p) .fst (Q.raise A (EM→ΩEM+1∙ {G = G}) p .fst unit)
    ≡ Q.raise M.Mapping M.delooping p .fst (λ _ → unit)
  evaluates p = cong (λ h → h .fst unit) (sym (D.iterated p))
