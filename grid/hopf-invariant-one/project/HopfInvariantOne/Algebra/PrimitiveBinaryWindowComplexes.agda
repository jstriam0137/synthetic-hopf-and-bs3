{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryWindowComplexes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Cubical.Data.Nat.Order using (_<_; <-trans; ≤-refl)
open import Cubical.Data.Bool.Base using (Bool; false; true)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ColoredCobarHomology as Hom
import HopfInvariantOne.Algebra.PrimitiveBinaryColoredCobar as Coal
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Table
import HopfInvariantOne.Algebra.PrimitiveBinaryWeightProjection as Weight
import HopfInvariantOne.Algebra.CochainProjectionComplex as Project
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarBarFaces as Faces
import HopfInvariantOne.Algebra.FiniteCochainBiweight as Bi
import HopfInvariantOne.Comparison.Homology as H

module At (n : ℕ) (ks : Vec.Vec ℕ n) (w : ℕ → Bool) (m q : ℕ) where
  private module W = Weight.At n ks w q using (module C; module G; chain)
  module P = Project.At (W.C.complex q) W.chain (W.G.idem q) (W.G.idem (suc q)) (W.G.idem (suc (suc q))) using (sub; module M; module O)
  module Full = H.Construction P.sub using (Homology)
  module F = Faces.At n using (twice)
  module T = Table.At n using (A; table; homogeneous)
  wt : T.A → ℕ
  wt a = Table.weight ks (a .fst)
  module C = Coal.At n ks AC.Scalars F.twice using (coassociative)
  module N = Hom.At T.A wt T.table (T.homogeneous ks) AC.Scalars F.twice using (module Coalgebra)
  test : ℕ → Bool
  test j = j ≡ᵇ suc (suc q)
  module B = N.Coalgebra C.coassociative m test w using (module P; module HN)
