{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowRangeClient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import SuspendedEtaChain using (η₃)
import StableStems.ClassicalLow as C

zeroth : (k : ℕ) → GroupEquiv (C.Z.G k) ℤGroup
zeroth = C.degree

first : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (C.H.G k)
first = C.first

eta : (k : ℕ) → fst (fst (first k)) (1 , tt) ≡ ∣ C.H.suspend η₃ k ∣₂
eta = C.first-at-one
