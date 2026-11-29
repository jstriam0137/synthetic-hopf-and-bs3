{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.RankBounded.CanonicalEvaluation8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedPostcomposition using (compareNormalizedLifts)
import Hopf.Carriers.Canonical.Tower.CanonicalEvaluation8 as Low
import Hopf.Carriers.RankBounded.EvaluationPrefix8 as Prefix

module Construction {ℓ : Level} (C : Type ℓ)
  (pr le : C → C → Type ℓ) (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → C → Type ℓ) (propT : (p q : C) → isProp (T p q))
  (inside : (q p : C) → pr q p → (d : C) → T q d → T p d) (X : Type ℓ) where

  module P = Prefix.Construction C C pr le weak rank ident pr le weak rank T propT inside X
    using (module S; module R; module Solid)
  module N = Low.Construction C pr le weak rank ident T propT inside X
    using (Selection; module P; module Solid)
  module S = P.S using (Region; const9; res9)
  module E = P.R.E using (Image)

  module Solid (solid : (p : C) → isEquiv (S.const9 (T p) {X = X})) where
    module R = P.Solid solid using (module Reader; module At; model9)
    module L = N.Solid solid using (readerComparison)

    module At (m : R.Reader.Model9) (U V : S.Region) (propV : (p : C) → isProp (V p))
      (image : E.Image U V) (inclusion : (p : C) → U p → V p) (faces : N.Selection U)
      (bound : (p : C) → U p → rank p < 8) where
      module A = R.At U V propV image using (module Drop; prefix9)
      pair = N.P.canonicalTotal8 U V propV image
      restricted : NormalizedMap (S.const9 V {X = X}) (S.const9 U {X = X})
      restricted = S.res9 {U = U} {V = V} inclusion {X = X} , (λ x → refl)

      abstract
        native : R.Reader.readPair9 m U V propV image ≡ restricted
        native = compareNormalizedLifts (S.const9 V {X = X}) (S.const9 U {X = X})
          (A.Drop.equivalence bound) (R.Reader.readPair9 m U V propV image) restricted
          (A.prefix9 m ∙ L.readerComparison (R.model9 m) U V pair inclusion faces propV)
