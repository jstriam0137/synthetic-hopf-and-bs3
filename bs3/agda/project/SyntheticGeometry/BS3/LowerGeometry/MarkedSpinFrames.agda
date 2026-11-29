{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.MarkedSpinFrames where

-- The actual local spin construction also controls every finite marking
-- cover.  These bounds and the small marked orders are produced data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.LowerGeometry.ActualSpinFrames as Spin
import SyntheticGeometry.Octahedral.SmallMarkedBaseLoops as Count

module Marked (M : C.Base → Type₀) (set-M : (U : C.Base) → isSet (M U)) where
  Base : Type₁
  Base = Σ C.Base M
  Reordered : Type₁
  Reordered = Σ[ b ∈ Base ] F.FramesAt (b .fst)
  Total : Type₁
  Total = Σ[ w ∈ F.Frames ] M (w .fst)
  reorder : Iso Reordered Total
  Iso.fun reorder ((U , m) , t) = (U , t) , m
  Iso.inv reorder ((U , t) , m) = (U , m) , t
  Iso.sec reorder _ = refl
  Iso.ret reorder _ = refl
  abstract
    two-type-is-groupoid : isGroupoid (Tr.∥ Total ∥ 4)
    two-type-is-groupoid = isOfHLevelRespectEquiv 3
      (isoToEquiv (Tr.mapCompIso {n = 4} reorder))
      (Spin.truncated-family-groupoid (λ b → F.FramesAt (b .fst))
        (isGroupoidΣ C.base-groupoid (λ U → isSet→isGroupoid (set-M U)))
        (λ b → Spin.local-two-type-is-groupoid (b .fst)))

abstract
  axis-two-type-is-groupoid : isGroupoid (Tr.∥ F.Marks.Axial ∥ 4)
  axis-two-type-is-groupoid = Marked.two-type-is-groupoid C.Axes O.axes-set
  diagonal-two-type-is-groupoid : isGroupoid (Tr.∥ F.Marks.DiagonalFrames ∥ 4)
  diagonal-two-type-is-groupoid = Marked.two-type-is-groupoid O.Diagonals O.diagonals-set
  common-two-type-is-groupoid : isGroupoid (Tr.∥ F.Marks.Flags ∥ 4)
  common-two-type-is-groupoid = Marked.two-type-is-groupoid
    (λ U → C.Axes U × O.Diagonals U) (λ U → isSet× (O.axes-set U) (O.diagonals-set U))

module Orders = Count.WithLocalTwo Spin.local-pi-two using (pole-order; flag-order)
open Orders public
