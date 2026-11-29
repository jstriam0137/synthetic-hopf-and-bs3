{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.Cellular.ClosedCapView where

-- A typed view of the original full-subcomplex cap chart. This exposes
-- its exact values without duplicating the complete sorted implementation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sum using (inl)
open import Cubical.Relation.Nullary
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.ColoredCaps as C

module View {ℓ : Level} {S : Type ℓ} (set-S : isSet S) (decide : Discrete S)
  (original : F.Presentation ℓ) (set-vertices : isSet (F.Presentation.Vertex original))
  (label : F.Presentation.Vertex original → C.cap_label S)
  (edge-ok : (e : F.Presentation.Edge original)
    → C.compatible (label (F.Presentation.source original e)) (label (F.Presentation.target original e)))
  (face-ok : (t : F.Presentation.Triangle original)
    → C.meets_cap (label (F.Presentation.source original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.last original t)))) where
  Equator : Type ℓ
  Equator = C.Sorted.Equator set-S original set-vertices label edge-ok face-ok
  module Raw where
    Realization : S → Type ℓ
    Realization = C.Sorted.Closed.Raw.Realization set-S original set-vertices label edge-ok face-ok decide
  full-cap-chart : ((s : S) → isContr (Raw.Realization s)) → F.Realization original ≃ J.join S Equator
  full-cap-chart = C.Sorted.Closed.full-cap-chart set-S original set-vertices label edge-ok face-ok decide
  full-cap-chart-pole : (disks : (s : S) → isContr (Raw.Realization s))
    (s : S) (v : F.Presentation.Vertex original) → label v ≡ inl s
    → full-cap-chart disks .fst (F.realization-vertex v) ≡ J.inl s
  full-cap-chart-pole = C.Sorted.Closed.full-cap-chart-pole set-S original set-vertices label edge-ok face-ok decide
