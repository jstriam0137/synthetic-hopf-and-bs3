{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ExternalCupBasisEntry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Ring
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1∙)
import HopfInvariantOne.Geometry.IteratedCoefficientSquare as Q
import HopfInvariantOne.Geometry.ExternalCupCoefficientLoop as S

module At (Y : Type₀) (R : Ring ℓ-zero) (m : ℕ) (b : Y → EM (Ring→AbGroup R) (suc m)) where
  module E = S.At Y R m b
  A : ℕ → Pointed₀
  A = EM∙ (Ring→AbGroup R)
  B : ℕ → Pointed₀
  B = λ p → E.M.Mapping (E.deg p)
  unit = RingStr.1r (R .snd)
  module D = Q.Diagram A B (EM→ΩEM+1∙ {G = E.G}) E.up E.column E.commutes

  -- The prescribed p-fold loop of the cup comparison takes the unit
  -- generator in the p-th homotopy group to the prescribed class b.
  evaluates : (p : ℕ) → Q.lift-map p (E.column p) .fst (Q.raise A (EM→ΩEM+1∙ {G = E.G}) p .fst unit)
    ≡ Q.raise B E.up p .fst b
  evaluates p = cong (λ h → h .fst unit) (sym (D.iterated p)) ∙ cong (Q.raise B E.up p .fst) E.read-unit
