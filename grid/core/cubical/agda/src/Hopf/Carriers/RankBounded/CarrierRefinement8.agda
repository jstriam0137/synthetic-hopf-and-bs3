{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.RankBounded.CarrierRefinement8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Hopf.Foundations.NormalizedPostcomposition using (compareNormalizedLifts)
import Hopf.Carriers.Boundary.Frames.CarrierRefinement8 as Low
import Hopf.Carriers.RankBounded.EvaluationPrefix8 as Prefix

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

  module L = Low.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  module PT = Prefix.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module PK = Prefix.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
  module S = PT.S
  module Target = PT.Target
  module EK = PK.R.E
  open L public using (smallImage)

  module Solid (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Small = PT.Solid solidT
    module Large = PK.Solid solidK
    module Factor = L.Solid solidT solidK

    module At (m : Small.Reader.Model9) (n : Large.Reader.Model9)
      (U : S.Region) (V : EK.Ambient) (propV : (d : D) → isProp (V d))
      (image : EK.Image U V) (bound : (p : C) → U p → rank p < 8) where
      module T' = Small.At U V propV (smallImage U V image)
      module K' = Large.At U V propV image

      abstract
        comparison : Small.Reader.readPair9 m U V propV (smallImage U V image)
          ≡ Large.Reader.readPair9 n U V propV image
        comparison = compareNormalizedLifts (Target.const9 V {X = X}) (S.const9 U {X = X})
          (T'.Drop.equivalence bound) (Small.Reader.readPair9 m U V propV (smallImage U V image))
          (Large.Reader.readPair9 n U V propV image)
          (T'.prefix9 m ∙ Factor.carrierRefinement8 (Small.model9 m) (Large.model9 n) U V propV image
            ∙ sym (K'.prefix9 n))
