{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.CanonicalEvaluationIdentity3 where

-- Constructor certificates extracted at a fresh interval from the
-- already checked reflexive whole-path naturalities. These are ordinary
-- fibrant identities and retain the complete normalized cochain path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Cochains.CanonicalEvaluation3 as Core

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
    open B.Solid solid using (Input; mapInput; restrictInput; readback; mapReadback; sourceReadback)

    mapLine : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) (i : I) →
      Id.Identity (mapReadback {U = U} {V = V} {W = W} j pair inclusion faces witness i)
        (cong (strictPrecomposeNormalized (S.const9 W {X = X}) (S.res9 j {X = X})
          (S.const3 U {X = X})) (readback U V pair inclusion faces witness))
    mapLine j pair inclusion faces witness i = Id.identity

    mapIdentity : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram3 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      Id.Identity (readback U W (P.mapTotal3 j pair) (λ p u → j p (inclusion p u)) faces
        (mapInput j pair inclusion faces witness))
        (cong (strictPrecomposeNormalized (S.const9 W {X = X}) (S.res9 j {X = X})
          (S.const3 U {X = X})) (readback U V pair inclusion faces witness))
    mapIdentity {U = U} {V = V} {W = W} j pair inclusion faces witness =
      mapLine {U = U} {V = V} {W = W} j pair inclusion faces witness i1

    sourceLine : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram3 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V)
      (witness : Input V W pair inclusion faces) (i : I) →
      Id.Identity (sourceReadback {U = U} {V = V} {W = W} j pair inclusion faces witness i)
        (cong (postcomposeNormalized (S.const9 W {X = X}) (S.const3 V {X = X})
          (S.res3 j {X = X})) (readback V W pair inclusion faces witness))
    sourceLine j pair inclusion faces witness i = Id.identity

    sourceIdentity : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram3 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V)
      (witness : Input V W pair inclusion faces) →
      Id.Identity (readback U W (P.restrictTotal3 j pair) (λ p u → inclusion p (j p u))
          (λ p u → faces p (j p u)) (restrictInput j pair inclusion faces witness))
        (cong (postcomposeNormalized (S.const9 W {X = X}) (S.const3 V {X = X})
          (S.res3 j {X = X})) (readback V W pair inclusion faces witness))
    sourceIdentity {U = U} {V = V} {W = W} j pair inclusion faces witness =
      sourceLine {U = U} {V = V} {W = W} j pair inclusion faces witness i1
