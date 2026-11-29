{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.ConeExtensions.MapValue4 where

-- Required whole-path naturalities for the stage5 retained successor.
-- Their fresh-interval Identity cache prevents repeated expansion of the
-- entire normalized path in the next homotopy endpoint conversion.
open import Cubical.Foundations.Prelude
import Hopf.Foundations.InductiveIdentity as Id
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Canonical.Cones.CanonicalEvaluation4 as Core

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

    mapValue : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram4 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) (i : I) (s : S.Cochain9 W X) →
      Id.Identity {A = S.Cochain4 U X}
        (fst (readback U V pair inclusion faces witness i) (S.res9 j {X = X} s))
        (fst (readback U W (P.mapTotal4 {U = U} {V = V} {W = W} j pair) (λ p u → j p (inclusion p u)) faces
          (mapInput {U = U} {V = V} {W = W} j pair inclusion faces witness) i) s)
    mapValue {U = U} {V = V} {W = W} j pair inclusion faces witness i s =
      Id.identity {A = S.Cochain4 U X} {x = fst (readback U W (P.mapTotal4 {U = U} {V = V} {W = W} j pair) (λ p u → j p (inclusion p u)) faces
          (mapInput {U = U} {V = V} {W = W} j pair inclusion faces witness) i) s}
