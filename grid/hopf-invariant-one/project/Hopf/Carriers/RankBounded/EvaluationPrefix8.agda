{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.RankBounded.EvaluationPrefix8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reading
import Hopf.Carriers.RankBounded.Projection8 as Projection

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (X : Type ℓ) where

  module R = Reading.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
  module P = Projection.Construction C pr le weak rank ident
  module S = P.S
  module Target = R.Target

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Reader = R.Solid solid

    model9 : Reader.Model9 → Reader.Model8
    model9 m = Reader.previous9 m

    module At (U : S.Region) (V : R.E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : R.Image U V) where
      module Drop = P.At U X
      unit = Target.const9 V {X = X}

      abstract
        prefix9 : (m : Reader.Model9) →
          postcomposeNormalized unit (S.const9 U {X = X}) Drop.drop9
            (Reader.readPair9 m U V propV image)
          ≡ Reader.readPair8 (model9 m) U V propV image
        prefix9 m = Reader.prefixPair9 m U V propV image

