{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.RankBounded.Projection8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedStageStability as Stability

module Construction {ℓ : Level} (C : Type ℓ)
  (pr le : C → C → Type ℓ) (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p) where
  module Stage = Stability.Construction C pr le weak ident rank
  module S = Stage.C

  module At (U : S.Region) (X : Type ℓ) where
    module St = Stage.Target U X

    drop9 : S.Cochain9 U X → S.Cochain8 U X
    drop9 s = S.lower9 s

    abstract
      dropEquiv : St.RankBound 8 → isEquiv drop9
      dropEquiv bound = St.discard9 (St.vacantAbove bound (0 , refl))

    equivalence : St.RankBound 8 → S.Cochain9 U X ≃ S.Cochain8 U X
    equivalence bound = drop9 , dropEquiv bound
