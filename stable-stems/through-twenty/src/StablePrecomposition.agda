{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StablePrecomposition where

-- A stable right factor merely desuspends by Freudenthal.
-- Additivity is a proposition, so no desuspension has to be chosen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isProp→isOfHLevelSuc)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; +∸)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsGroupHom)
open import StableStems.Range using (module Stem)
import StemSeven.EtaPre as Pre

module StableRight (s k : ℕ) where
  private
    module R = Stem s
    n = k + s
    m = k + (s + s)
    E = suspMap {A = S₊∙ (suc n)} m

    abstract
      connected : isConnectedFun (suc k) E
      connected = subst (λ i → isConnectedFun i E)
        (cong (_∸ m) expanded ∙ +∸ (suc k) m) (isConnectedSuspMap m n)
        where
        expanded : n + suc n ≡ suc k + m
        expanded = solveℕ!

  precompose : (g : R.Representative k) (A : Pointed₀) →
    GroupHom (π'Gr (suc n) A) (π'Gr (suc m) A)
  fst (precompose g A) = ST.map (_∘∙ g)
  snd (precompose g A) = Tr.rec
    (isProp→isOfHLevelSuc k (isPropIsGroupHom F H {f = ST.map (_∘∙ g)}))
    (λ { (v , p) → subst additive p (snd (Pre.With.At.by v A)) })
    (fst (connected g))
    where
    F = π'Gr (suc n) A
    H = π'Gr (suc m) A
    additive : R.Representative k → Type₀
    additive w = IsGroupHom (snd F) (ST.map (_∘∙ w)) (snd H)
