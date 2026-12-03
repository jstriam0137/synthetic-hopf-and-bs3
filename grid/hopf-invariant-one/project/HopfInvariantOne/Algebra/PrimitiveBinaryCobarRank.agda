{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryCobarRank where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; invIso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PrimitiveBinaryWeightedCobarBasis as Wt
import HopfInvariantOne.Algebra.DirectSumSubsetBasis as Subset
import HopfInvariantOne.Algebra.CochainProjectionHomology as Projector
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

-- For r = suc q, choose s to test equality with the desired internal
-- weight. The source is the direct sum on the literal count vectors
-- of length r and selected weight. The target is the homology of
-- the subcomplex of those homogeneous normalized cochains.
module At (n : ℕ) (ks : Vec.Vec ℕ n) (s : ℕ → Bool) (q : ℕ) where
  module W = Wt.At n ks s q
  module P = Projector.At (W.C.complex q) W.chain (W.G.idem q) (W.G.idem (suc q)) (W.G.idem (suc (suc q)))
  module U = Subset.Construction (W.B.Counts.V.Index (suc q)) AC.Scalars W.keep

  private
    fixed : Iso (U.Selected.Group .fst) (Σ[ x ∈ W.S.Total .fst ] W.S.select W.keep .fst x ≡ x)
    Iso.fun fixed z = z .fst , U.Selected.fixed z
    Iso.inv fixed (x , e) = x , sym (cong (U.Selected.discard .fst) e) ∙ W.S.complement-annihilates W.keep x
    Iso.sec fixed z = Σ≡Prop (λ _ → AbGroupStr.is-set (W.S.Total .snd) _ _) refl
    Iso.ret fixed z = Σ≡Prop (λ _ → AbGroupStr.is-set (W.S.Total .snd) _ _) refl

  basis : AbGroupEquiv U.Basis.Total P.Sub.Homology
  basis .fst = isoToEquiv (compIso (compIso (compIso (equivToIso (U.equivalence .fst)) fixed) W.weight-equivalence)
    (invIso P.fixed-classes))
  basis .snd = compGroupHom (compGroupHom U.inclusion (GroupEquiv→GroupHom W.B.count-basis)) P.Pr.onHomologyHom .snd
