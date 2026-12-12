{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementStructural2FillerSquare where

-- The ambient law is retained as its full square with the structural
-- program path on the free edge. It is projected from an actual path
-- in the contractible complete-filler space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierRefinementStructural2Filler as Filler
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as Kernel
import Hopf.Foundations.ContractibleEndpointSquares as Endpoint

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

  module Base = Filler.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  module SP = Base.SP
  module LP = Base.LP
  module Small = Base.Small
  module Target = Base.Target

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module H = Base.Solid solidK

    ambientFillerSquare2 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
      PathP (λ i → H.sourceFillers2 U W (LP.mapTotal2 inclusion pair)
        ≡ H.targetFillerPath2 U V W inclusion pair (~ i))
        (H.comparisonFillers2 U W (LP.mapTotal2 inclusion pair))
        (cong (H.preFillers2 U V W inclusion pair) (H.comparisonFillers2 U V pair))
    ambientFillerSquare2 U V W inclusion pair i k p r u = Endpoint.pathOverSquare
      (H.At.contractible U W (LP.mapTotal2 inclusion pair) p r u)
      (λ _ → H.At.source U W (LP.mapTotal2 inclusion pair) p r u)
      (λ z → H.targetFillerPath2 U V W inclusion pair (~ z) p r u)
      (H.At.comparison U W (LP.mapTotal2 inclusion pair) p r u)
      (λ z → Kernel.mapFiller
        (strictPrecomposeNormalized (Target.const9 W {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv1 (SP.Below p)))
        (H.At.comparison U V pair p r u z)) i k

    ambientSquare2 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
      PathP (λ i → H.directPair2 U W (LP.mapTotal2 inclusion pair)
        ≡ Small.makePair2 U W (Base.structuralAmbient2 inclusion pair i))
        (H.directFactorization2 U W (LP.mapTotal2 inclusion pair))
        (cong (strictPrecomposeNormalized (Target.const9 W {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv2 U))
          (H.directFactorization2 U V pair))
    ambientSquare2 U V W inclusion pair i k =
      H.interpretFillers2 U W (LP.mapTotal2 inclusion pair)
        (ambientFillerSquare2 U V W inclusion pair i k)
