{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Boundary.Source4 where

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

    sourceReadback : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram4 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V)
      (witness : Input V W pair inclusion faces) →
      cong (postcomposeNormalized (S.const9 W {X = X}) (S.const4 V {X = X})
        (S.res4 j {X = X})) (readback V W pair inclusion faces witness)
      ≡ readback U W (P.restrictTotal4 {U = U} {V = V} {W = W} j pair) (λ p u → inclusion p (j p u))
          (λ p u → faces p (j p u)) (restrictInput {U = U} {V = V} {W = W} j pair inclusion faces witness)
    sourceReadback j pair inclusion faces witness = refl

