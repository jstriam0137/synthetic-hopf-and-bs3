{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementLocalTail2Filler where

-- A full local tail square is chosen only over the solid carrier Kp.
-- Its ambient extension pastes the actual lifted ambient square and
-- the actual program filler, retaining the complete normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; normalizedMapsContractible)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierRefinementCanonicalCell3Filler as Cells
import Hopf.Carriers.Induction.CarrierRefinementStructural2FillerSquare as Square
import Hopf.Foundations.NormalizedAmbientTail as Tail

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T K : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (propK : (p : C) (d : D) → isProp (K p d))
  (insideT : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (insideK : (q p : C) → pr q p → (d : D) → K q d → K p d)
  (j : (p : C) (d : D) → T p d → K p d)
  (X : Type ℓ) where

  module Cell = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  module SP = Cell.SP
  module LP = Cell.LP
  module Small = Cell.Small
  module Target = Cell.Target
  module Prior = Cell.Prior
  module Squares = Square.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X

  localAlignment2 : (V : SP.Ambient) (p : C) (inclusion : SP.Inc (K p) V) →
    Prior.structuralTotal2 (LP.mapTotal2 inclusion (Cell.localLarge2 p))
    ≡ SP.mapTotal2 inclusion (Cell.localRight2 p)
  localAlignment2 V p inclusion =
    Prior.structuralAmbient2 inclusion (Cell.localLarge2 p)
    ∙ cong (SP.mapTotal2 inclusion) (Cell.localProgram2 p)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Local = Cell.Solid solidK
    module R = Local.R
    module H = Prior.Solid solidK
    module A = Squares.Solid solidK

    abstract
      localTailSquare2 : (p : C) →
        PathP (λ i → H.directFactorization2 (SP.Below p) (K p) (Cell.localLarge2 p) i
          ≡ R.localAfter2 p)
          (R.localComparison2 p)
          (cong (Small.makePair2 (SP.Below p) (K p)) (Cell.localProgram2 p))
      localTailSquare2 p = isProp→PathP
        (λ i → isProp→isSet
          (isContr→isProp (normalizedMapsContractible
            (Target.const9 (K p) {X = X} , solidK p)
            (Small.constEnv2 (SP.Below p))))
          (H.directFactorization2 (SP.Below p) (K p) (Cell.localLarge2 p) i)
          (R.localAfter2 p))
        (R.localComparison2 p)
        (cong (Small.makePair2 (SP.Below p) (K p)) (Cell.localProgram2 p))

    movingTail2 : (V : SP.Ambient) (p : C) (inclusion : SP.Inc (K p) V) →
      PathP (λ i → H.directFactorization2 (SP.Below p) V
        (LP.mapTotal2 inclusion (Cell.localLarge2 p)) i
        ≡ Small.makePair2 (SP.Below p) V (SP.mapTotal2 inclusion (Cell.localRight2 p)))
        (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv2 (SP.Below p)))
          (R.localComparison2 p))
        (cong (Small.makePair2 (SP.Below p) V) (localAlignment2 V p inclusion))
    movingTail2 V p inclusion = Tail.Structure.extend
      (Target.const9 V {X = X}) (Small.constEnv2 (SP.Below p))
      (Small.makePair2 (SP.Below p) V)
      (Prior.structuralAmbient2 inclusion (Cell.localLarge2 p))
      (cong (SP.mapTotal2 inclusion) (Cell.localProgram2 p))
      (H.directFactorization2 (SP.Below p) V (LP.mapTotal2 inclusion (Cell.localLarge2 p)))
      (cong pre (H.directFactorization2 (SP.Below p) (K p) (Cell.localLarge2 p)))
      (A.ambientSquare2 (SP.Below p) (K p) V inclusion (Cell.localLarge2 p))
      (cong pre (R.localComparison2 p))
      (λ i j → pre (localTailSquare2 p i j))
      where
      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv2 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv2 (SP.Below p))
