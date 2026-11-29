{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.RankBounded.Projection2 where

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

    drop3 : S.Cochain3 U X → S.Cochain2 U X
    drop3 s = S.lower3 s

    drop4 : S.Cochain4 U X → S.Cochain2 U X
    drop4 s = drop3 (S.lower4 s)

    drop5 : S.Cochain5 U X → S.Cochain2 U X
    drop5 s = drop4 (S.lower5 s)

    drop6 : S.Cochain6 U X → S.Cochain2 U X
    drop6 s = drop5 (S.lower6 s)

    drop7 : S.Cochain7 U X → S.Cochain2 U X
    drop7 s = drop6 (S.lower7 s)

    drop8 : S.Cochain8 U X → S.Cochain2 U X
    drop8 s = drop7 (S.lower8 s)

    drop9 : S.Cochain9 U X → S.Cochain2 U X
    drop9 s = drop8 (S.lower9 s)

    abstract
      dropEquiv : St.RankBound 2 → isEquiv drop9
      dropEquiv bound = snd (compEquiv (S.lower9 , St.discard9 (St.vacantAbove bound (6 , refl)))
          (compEquiv (S.lower8 , St.discard8 (St.vacantAbove bound (5 , refl)))
          (compEquiv (S.lower7 , St.discard7 (St.vacantAbove bound (4 , refl)))
          (compEquiv (S.lower6 , St.discard6 (St.vacantAbove bound (3 , refl)))
          (compEquiv (S.lower5 , St.discard5 (St.vacantAbove bound (2 , refl)))
          (compEquiv (S.lower4 , St.discard4 (St.vacantAbove bound (1 , refl)))
          (S.lower3 , St.discard3 (St.vacantAbove bound (0 , refl)))))))))

    equivalence : St.RankBound 2 → S.Cochain9 U X ≃ S.Cochain2 U X
    equivalence bound = drop9 , dropEquiv bound
