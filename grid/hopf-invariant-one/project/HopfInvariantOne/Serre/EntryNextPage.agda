{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.EntryNextPage where

-- For precision t=r+u, the conventional entry has an honest incoming
-- column index even on the p=0 axis. The previous page lives at suc t.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
import HopfInvariantOne.Serre.IteratedStableExactCouple as I
import HopfInvariantOne.Serre.IsolatedNextPage as Isolated

abstract
  next-index : (r u p : ℕ) → suc (r + (2 + (u + p))) ≡ 3 + ((r + u) + p)
  next-index r u p = solveℕ!

module At {ℓ : Level} (C : Couple 0 ℓ) (r u p b : ℕ) where
  module P = I.Construction C using (module Page; differential)
  t = r + u
  N = (3 + (t + p)) + b
  q = 3 + (t + p)
  k = 2 + (u + p)
  Incoming = P.Page.Layer r N k (suc t)
  Outgoing = P.Page.Layer r (2 + N) (advance r (advance r k)) (suc t)
  Next = P.Page.Layer (suc r) N q t
  Middle = P.Page.Layer r (suc N) (suc q) (suc t)

  module Raw = Isolated.Page C r N k t using (isolated; outgoing-injective)
  private
    index = next-index r u p

  abstract
    isolated : isContr (Incoming .fst) → isContr (Outgoing .fst) → AbGroupEquiv Next Middle
    isolated i o = subst (λ j → AbGroupEquiv (P.Page.Layer (suc r) N j t)
                         (P.Page.Layer r (suc N) (suc j) (suc t))) index (Raw.isolated i o)

    outgoing-injective : isContr (Incoming .fst) → isContr (Next .fst)
      → isInjective (P.differential r (suc N) (suc q) (suc t))
    outgoing-injective i z = subst (λ j → isInjective (P.differential r (suc N) (suc j) (suc t)))
      index (Raw.outgoing-injective i (subst (λ j → isContr (P.Page.Layer (suc r) N j t .fst)) (sym index) z))
