{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.RankBounded.CanonicalEvaluation4 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedPostcomposition using (compareNormalizedLifts)
import Hopf.Cochains.CanonicalEvaluation4 as Low
import Hopf.Carriers.RankBounded.EvaluationPrefix4 as Prefix

module Construction {ℓ : Level} (C : Type ℓ)
  (pr le : C → C → Type ℓ) (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → C → Type ℓ) (propT : (p q : C) → isProp (T p q))
  (inside : (q p : C) → pr q p → (d : C) → T q d → T p d) (X : Type ℓ) where

  module P = Prefix.Construction C C pr le weak rank ident pr le weak rank T propT inside X
  module N = Low.Construction C pr le weak rank ident T propT inside X
  module S = P.S
  module E = P.R.E

  module Solid (solid : (p : C) → isEquiv (S.const9 (T p) {X = X})) where
    module R = P.Solid solid
    module L = N.Solid solid

    module At (m : R.Reader.Model9) (U V : S.Region) (propV : (p : C) → isProp (V p))
      (image : E.Image U V) (inclusion : (p : C) → U p → V p) (faces : N.Selection U)
      (bound : (p : C) → U p → rank p < 4) where
      module A = R.At U V propV image
      pair = N.P.canonicalTotal4 U V propV image
      witness = L.canonical U V propV pair inclusion faces
      restricted : NormalizedMap (S.const9 V {X = X}) (S.const9 U {X = X})
      restricted = S.res9 {U = U} {V = V} inclusion {X = X} , (λ x → refl)

      abstract
        native : R.Reader.readPair9 m U V propV image ≡ restricted
        native = compareNormalizedLifts (S.const9 V {X = X}) (S.const9 U {X = X})
          (A.Drop.equivalence bound) (R.Reader.readPair9 m U V propV image) restricted
          (A.prefix9 m ∙ L.readerComparison (R.model9 m) U V pair inclusion faces witness)
