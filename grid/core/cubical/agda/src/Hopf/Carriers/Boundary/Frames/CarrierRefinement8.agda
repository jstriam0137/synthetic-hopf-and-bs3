{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Frames.CarrierRefinement8 where

-- The full carrier-refinement conclusion through 8 bounded layers. Both readers include their actual canonical environments.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Carriers.NormalizedCarrierComparison
import Hopf.Carriers.Boundary.Frames.CarrierRefinementEvaluation8 as Reading
import Hopf.Carriers.Boundary.Canonical.Canonical8 as Canonical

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

  module R = Reading.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  module ET = R.RT.E
  module EK = R.RK.E
  module S = R.S
  module Target = R.Target

  smallImage : (U : S.Region) (V : ET.Ambient) → EK.Image U V → ET.Image U V
  smallImage U V image p u d t = image p u d (j p d t)

  module Solid
    (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Readers = R.Solid solidT solidK
    module Small = R.RT.Solid solidT using (Model8; readPair8; readEnvPair8)
    module Large = R.RK.Solid solidK using (Model8; readPair8; readEnvPair8)
    module Phi = Readers.Phi
    module Factor = Canonical.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (factorization8)

    carrierRefinement8 : (m : Small.Model8) (n : Large.Model8)
      (U : S.Region) (V : ET.Ambient) (propV : (d : D) → isProp (V d))
      (image : EK.Image U V) →
      Small.readPair8 m U V propV (smallImage U V image)
      ≡ Large.readPair8 n U V propV image
    carrierRefinement8 m n U V propV image = throughEnvironments
      (Target.const9 V {X = X}) (EK.constEnv8 U) (ET.constEnv8 U)
      (S.const8 U {X = X})
      (EK.canonicalPair8 U V propV image)
      (ET.canonicalPair8 U V propV (smallImage U V image)) (Phi.pair8 U)
      (Small.readEnvPair8 m U) (Large.readEnvPair8 n U)
      (Factor.factorization8 U V propV
        (EK.P.canonicalTotal8 U V propV image)
        (ET.P.canonicalTotal8 U V propV (smallImage U V image)))
      (Readers.readerComparison8 m n U)
