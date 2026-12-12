{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryWeightedCobarBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
import HopfInvariantOne.Algebra.PrimitiveBinaryWeightBasisAction as Act
import HopfInvariantOne.Algebra.CochainFixedEquivalence as Fixed

-- Copy only the names used by this equivalence and its rank consumer.
module At (n : ℕ) (ks : Vec.Vec ℕ n) (s : ℕ → Bool) (q : ℕ) where
  open Act.At n ks s q public using (chain; keep; commute)
  module C = Act.At.C n ks s q using (complex)
  module G = Act.At.G n ks s q using (idem)
  module B where
    open Act.At.B n ks s q public using (count-basis)
    module Counts where
      module V = Act.At.B.Counts.V n ks s q using (Index)
  module H where
    open Act.At.H n ks s q public using (Homology)
    module Hg = Act.At.H.Hg n ks s q using (is-set)
  module S = Act.At.S n ks s q using (Total; select; complement-annihilates)
  module Map = Act.At.Map n ks s q using (onHomology)

  weight-equivalence : Iso (Σ[ x ∈ S.Total .fst ] S.select keep .fst x ≡ x)
    (Σ[ h ∈ H.Homology .fst ] Map.onHomology h ≡ h)
  weight-equivalence = Fixed.At.fixed (AbGroupStr.is-set (S.Total .snd)) H.Hg.is-set (B.count-basis .fst)
    (S.select keep .fst) Map.onHomology commute
