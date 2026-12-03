{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryCobarCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc; _^_)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.FinSet.Base using (FinSet; isFinSet; card)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSet→Discrete; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet≡; isFinSet→)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv; card→)
import Cubical.Data.Vec.Base as Vec
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarRank as Rank
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Counts
import HopfInvariantOne.Algebra.FiniteBinaryBasisCardinality as Cardinal
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

module At (n : ℕ) (ks : Vec.Vec ℕ n) (s : ℕ → Bool) (q : ℕ) where
  module R = Rank.At n ks s q using (module P; module W; module U; basis)
  bools : FinSet ℓ-zero
  bools = Bool , isFinSetBool
  indices : FinSet ℓ-zero
  indices = R.U.Index , isFinSetΣ (_ , Counts.Construction.count-finite n (suc q))
    (λ a → _ , isFinSet≡ bools (R.W.keep a) true)
  module Calculation = Cardinal.At.Basis indices R.P.Sub.Homology R.basis using (coordinates; finite; cardinality)
  open Calculation public
