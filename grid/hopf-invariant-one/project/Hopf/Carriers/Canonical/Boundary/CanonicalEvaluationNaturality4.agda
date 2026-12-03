{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Boundary.CanonicalEvaluationNaturality4 where

-- Required whole-path naturalities for the stage5 retained successor.
-- Their fresh-interval Identity cache prevents repeated expansion of the
-- entire normalized path in the next homotopy endpoint conversion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation4 as Core

import Hopf.Carriers.Canonical.Boundary.Ambient4 as Ambient
import Hopf.Carriers.Canonical.Boundary.Source4 as Source

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Core.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module P; Selection; module Solid)
  module S = B.S
  module P = B.P
  Selection = B.Selection
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    open B.Solid solid using (Input; mapInput; restrictInput; readback)

    open Ambient.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid public using (mapReadback)
    open Source.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid public using (sourceReadback)
