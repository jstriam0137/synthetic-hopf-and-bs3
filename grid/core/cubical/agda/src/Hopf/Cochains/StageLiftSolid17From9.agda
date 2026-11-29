{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.StageLiftSolid17From9 where

-- Ranks above eight are empty on a unit-axis room.  Stability therefore
-- lifts the derived nine-layer box contraction to the full seventeen
-- layers used by the actual wall chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedStageStability as Stages

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; Cochain9; const17; const9)
  module S = Stages.Construction Cell proper inclusive weaken reflexive rank
    using (module Target)

  abstract
    liftSolid : (U : Cell → Type ℓ) (X : Type ℓ)
      (bound : (p : Cell) → U p → rank p < 9) →
      isEquiv (C.const9 U {X = X}) → isEquiv (C.const17 U {X = X})
    liftSolid U X bound good =
      isEquiv[equivFunA≃B∘f]→isEquiv[f]
        (C.const17 U {X = X}) (S.Target.drop17to9Equiv U X bound)
        (subst isEquiv (sym (funExt (S.Target.drop17to9Constant U X))) good)
