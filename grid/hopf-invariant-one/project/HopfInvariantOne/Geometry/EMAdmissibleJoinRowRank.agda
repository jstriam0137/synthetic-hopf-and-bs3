{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleJoinRowRank where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Cubical.Data.Nat.Order using (_<_; _≤_)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
import HopfInvariantOne.Geometry.EMAdmissibleHomogeneousFace as Faces
import HopfInvariantOne.Geometry.ColoredJoinBinaryRowRank as Rank
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarCardinality as Count

module At (k D : ℕ) where
  private module F = Faces.At k D using (module J; module From)
  module From (prior : F.J.Previous) (m q t : ℕ) (room : suc (suc q) < m) (within : t ≤ D) where
    private
      n = suc F.J.H.Fd.n
      module A = F.From prior m q t within using (module G; homogeneous)
      module B = F.From prior m (suc q) t within using (module G; homogeneous)
      module R = Rank.At (EM ℤ/2 n) (0ₖ {G = ℤ/2} n) F.J.l F.J.H.H.weights m q t room using (module J; module Charts)
      module C = R.Charts A.G.L.chart A.G.U.chart B.G.U.chart using (module Faces)
      module H = C.Faces A.homogeneous B.homogeneous using (row-cardinality)
    module Source = R.J.Top.Geo.Source.C using (Homology)
    module Normal = Count.At F.J.l F.J.H.H.weights (_≡ᵇ t) q using (finite)
    row-cardinality : ∀ (fin : isFinSet (Source.Homology .fst)) → card (_ , fin) ≡ card (_ , Normal.finite)
    row-cardinality = H.row-cardinality
