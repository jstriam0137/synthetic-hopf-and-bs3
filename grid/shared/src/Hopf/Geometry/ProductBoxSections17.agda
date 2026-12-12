{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.ProductBoxSections17 where

-- Box contraction for the literal pair of input-cell posets.  Only finite
-- geometry is transported through the coordinate product isomorphism.
-- Cochains, restrictions and constants remain on the actual pair type.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.Data.Nat.Order as O
import Hopf.Geometry.GridProductBoxAssembly as Geometry
import Hopf.Cochains.BoxAssembly17 as Sections

module Construction (N m n : ℕ) (positiveN : 0 O.< N) where

  module P = Geometry.Construction N m n positiveN
    using (module G; module W; PairProper; pair-face-refl; pair-rank;
      pair-proper-prop; pair-face-then-proper; pair-rank-bound; RegionAssembly;
      principal; split; all-product-region-clips)
  module W = P.W
  module A = Sections.Construction P.G.PairCell P.PairProper P.G.PairFace fst
    P.pair-face-refl P.pair-rank P.pair-proper-prop P.pair-face-then-proper snd
    using (RegionData; regionData; Assembly; principal-cell; split; decomposition; module Target; module C)
  module C = A.C

  region : W.Region → A.RegionData
  region U = A.regionData (W.holds U) (W.prop U) (W.down U) (W.dec U)

  interpret : m + n O.< 17 → {U : W.Region}
    → P.RegionAssembly U → A.Assembly 17 (region U)
  interpret bound {U} (P.principal p here classify) =
    A.principal-cell (region U) p here classify
      (O.≤<-trans (P.pair-rank-bound p) bound)
  interpret bound {U} (P.split {L} {R} {O} d l r o) =
    A.split {U = region U} {L = region L} {R = region R} {O = region O}
      (A.decomposition (W.leftIn d) (W.rightIn d)
        (W.overlapLeft d) (W.overlapRight d) (W.overlapMember d) (W.covered d))
      (interpret bound l) (interpret bound r) (interpret bound o)

  module Target (X : Type₀) where

    Solid : W.Region → Type₀
    Solid U = isEquiv (C.const17 (W.holds U) {X = X})

    abstract
      solid : m + n O.< 17 → (U : W.Region) → P.RegionAssembly U → Solid U
      solid bound U tree = A.Target.constantEquiv17 X (interpret bound tree)

      allProductSolid : m + n O.< 17 → W.AllClips Solid P.G.total-walls W.full
      allProductSolid bound = W.map-all-clips (solid bound) P.all-product-region-clips

      iteratedProductSolid : m + n O.< 17
        → W.AllClips (W.AllClips Solid P.G.right-walls) P.G.left-walls W.full
      iteratedProductSolid bound =
        W.consecutive-clips P.G.left-walls P.G.right-walls (allProductSolid bound)
