{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinBinaryRowRank where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc; _≡ᵇ_; _^_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
import Cubical.Data.Vec.Base as Vec
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
import HopfInvariantOne.Algebra.PrimitiveBinaryFiniteWindow as Fin
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarCardinality as Count
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Geometry.ColoredJoinNormalization as Geometric

module At (B : Type₀) (b₀ : B) (n : ℕ) (ks : Vec.Vec ℕ n) (m q t : ℕ) (room : suc (suc q) < m) where
  module F = Fin.At n ks (_≡ᵇ t) m q room
  module C = Count.At n ks (_≡ᵇ t) q
  module N = Geometric.At B b₀ F.T.A F.wt F.T.table (F.T.homogeneous ks) AC.Scalars F.F.twice
  module J = N.Window F.C.coassociative m q t
  module Charts (a : AbGroupEquiv J.Top.L.M.O.S.S.A (J.G.Wt.Coeff q)) (b : AbGroupEquiv J.Top.L.M.O.U.S.A (J.G.Wt.Coeff (suc q)))
    (c : AbGroupEquiv J.Top.R.M.O.U.S.A (J.G.Wt.Coeff (suc (suc q)))) where
    module G = J.Charts a b c
    module Faces (p : G.G₀.P.Homogeneous) (v : G.G₀.Q.Homogeneous) where
      module S = G.Faces p v
      equivalence : AbGroupEquiv J.Top.Geo.Source.C.Homology F.Full.Homology
      equivalence = compGroupEquiv S.equivalence F.equivalence
      finite : isFinSet (J.Top.Geo.Source.C.Homology .fst)
      finite = EquivPresIsFinSet (invEquiv (equivalence .fst)) C.finite
      row-cardinality : ∀ (witness : isFinSet (J.Top.Geo.Source.C.Homology .fst)) → card (_ , witness) ≡ card (_ , C.finite)
      row-cardinality witness = cardEquiv (_ , witness) (_ , C.finite) PT.∣ equivalence .fst ∣₁
      count : card (_ , finite) ≡ 2 ^ card C.indices
      count = row-cardinality finite ∙ C.cardinality
