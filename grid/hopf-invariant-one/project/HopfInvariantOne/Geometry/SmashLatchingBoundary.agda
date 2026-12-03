{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashLatchingBoundary where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
import HopfInvariantOne.Geometry.SmashLatchingZero as Zero
import HopfInvariantOne.Geometry.ProjectedLayerBoundary as Boundary
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.StaircaseIncidence as Pair
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  module Z = Zero.At F G f g using (grid; module St; module Down; module Cell)
  module Cell (n i j : ℕ) {k : Slot (suc n)} {e : Edges (suc n)} (m : Pair.Miss (suc n) k e) where
    module K = Z.Cell m i j using (module L; projection; null-pointed)
    d = Z.Down.step n i j
    q = C.PointedArrow.quotient (Z.Down.step (suc n) i j)
    l = K.L.inclusion
    -- Separately usable for any geometric attachment square with this
    -- latching domain map. In particular there is a square without
    -- additional hypotheses taking the full lower staircase as codomain.
    module Along {B : Pointed ℓ} (a : K.L.L →∙ B) (b : B →∙ Z.St.Stair n i j)
      (square : (x : typ K.L.L) → b .fst (a .fst x) ≡ d .fst (l .fst x)) where
      module T = Boundary.At a d l b square q K.projection using (boundary; cofiber-map; projected; module Null)
      open T public using (boundary; cofiber-map; projected)
      null = T.Null.zero K.null-pointed
    module Whole = Along (d ∘∙ l) (idfun∙ _) (λ _ → refl)

  module Vertex (n i j : ℕ) (a : Slot n) (k : Slot (suc n)) where
    import HopfInvariantOne.Geometry.StaircaseCellSquare as Cells
    import HopfInvariantOne.Geometry.StaircasePointedCellSquare as Based
    module Cc = Cells.At Z.grid using (module V; attachment)
    module Bc = Based.At Z.grid using (square)
    module Missing (m : Pair.Miss (suc n) k (Cells.edgeOfSlot n a)) where
      module Actual = Cell.Along n i j m (Cc.attachment n i j a) (Cc.V.inclusion n i j a)
        (λ x t → Bc.square n i j a (~ t) .fst x)
      open Actual public using (boundary; cofiber-map; projected; null)
