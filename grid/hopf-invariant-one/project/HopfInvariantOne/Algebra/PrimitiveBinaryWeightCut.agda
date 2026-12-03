{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryWeightCut where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PrimitiveBinaryCountWeights as Weights
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Table
import HopfInvariantOne.Algebra.ColoredCobarWeightHom as Gate
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarComplex as Cobar
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Select
import HopfInvariantOne.Comparison.Homology as HC

-- The explicit count-vector basis intertwines weight projection on
-- cochains with selection of count vectors of the same internal weight.
module At (n : ℕ) (ks : Vec.Vec ℕ n) (s : ℕ → Bool) where
  module W = Weights.At n ks using (module T; module F; module W; atomic; select-atomic)
  module C = Cobar.At n using (complex; module F)
  module G = Gate.At W.T.A (λ a → Table.weight ks (a .fst)) W.T.table (W.T.homogeneous ks) AC.Scalars W.F.twice s using (cut; square; idem)
  open G public using (cut)
