{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.ProductRegionSections9 where

-- Regional rank bounds give stage9 solidity on the literal product
-- poset, even when the ambient product has dimension16.  This avoids
-- constructing all seventeen stages just to contract a unit-axis box.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Nat.Order as O
import Hopf.Geometry.GridProductBoxAssembly as Geometry
import Hopf.Cochains.BoxAssembly9 as Sections
import Hopf.Cochains.BoundedCochains as Core

module Construction (N m n : ℕ) (positiveN : 0 O.< N) where
  module P = Geometry.Construction N m n positiveN
    using (module G; module W; PairProper; pair-face-refl; pair-rank;
      pair-proper-prop; pair-face-then-proper; RegionAssembly; principal; split)
  module W = P.W
  module A = Sections.Construction P.G.PairCell P.PairProper P.G.PairFace fst
    P.pair-face-refl P.pair-rank P.pair-proper-prop P.pair-face-then-proper snd
    using (RegionData; regionData; Assembly; principal-cell; split; decomposition; module Target)
  module C = Core.Construction P.G.PairCell P.PairProper P.G.PairFace fst P.pair-rank
    using (const9)

  region : W.Region → A.RegionData
  region U = A.regionData (W.holds U) (W.prop U) (W.down U) (W.dec U)

  RankBound : W.Region → Type₀
  RankBound U = (p : P.G.PairCell) → W.holds U p → P.pair-rank p O.< 9

  interpret : {U : W.Region} → RankBound U → P.RegionAssembly U →
    A.Assembly 9 (region U)
  interpret {U} bound (P.principal p here classify) =
    A.principal-cell (region U) p here classify (bound p here)
  interpret {U} bound (P.split {L} {R} {O} d l r o) =
    A.split {U = region U} {L = region L} {R = region R} {O = region O}
      (A.decomposition (W.leftIn d) (W.rightIn d)
        (W.overlapLeft d) (W.overlapRight d) (W.overlapMember d) (W.covered d))
      (interpret (λ p u → bound p (W.leftIn d p u)) l)
      (interpret (λ p u → bound p (W.rightIn d p u)) r)
      (interpret (λ p u → bound p (W.leftIn d p (W.overlapLeft d p u))) o)

  module Target (X : Type₀) where
    abstract
      solid : (U : W.Region) → P.RegionAssembly U → RankBound U →
        isEquiv (C.const9 (W.holds U) {X = X})
      solid U tree bound = A.Target.constantEquiv9 X (interpret bound tree)
