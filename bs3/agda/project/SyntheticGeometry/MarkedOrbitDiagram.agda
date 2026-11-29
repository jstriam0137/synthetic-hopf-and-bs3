{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.MarkedOrbitDiagram where

-- The actual span of pairs of markings over one frame space.  The finite
-- marking types are allowed to be small while the frame space lives in a
-- larger universe.  All truncation bounds below come from the displayed
-- fibres of these projection maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fibration
open import Cubical.HITs.Pushout
open import SyntheticGeometry.TruncatedMaps
import SyntheticGeometry.OrbitDiagram as Orbit

module Markings {ℓ ℓa ℓd : Level}
  {W : Type (ℓ-max ℓ (ℓ-max ℓa ℓd))}
  (A : W → Type ℓa) (D : W → Type ℓd)
  (set-A : (w : W) → isSet (A w))
  (set-D : (w : W) → isSet (D w)) where

  private
    ℓtotal = ℓ-max ℓ (ℓ-max ℓa ℓd)

  AxisMarks : Type ℓtotal
  AxisMarks = Σ W A

  DiagonalMarks : Type ℓtotal
  DiagonalMarks = Σ W D

  FlagMarks : Type ℓtotal
  FlagMarks = Σ W (λ w → A w × D w)

  forget-diagonal : FlagMarks → AxisMarks
  forget-diagonal (w , a , d) = w , a

  forget-axis : FlagMarks → DiagonalMarks
  forget-axis (w , a , d) = w , d

  axis-forget : AxisMarks → W
  axis-forget = fst

  diagonal-forget : DiagonalMarks → W
  diagonal-forget = fst

  private
    left-reorder : Iso FlagMarks (Σ AxisMarks (D ∘ fst))
    left-reorder .Iso.fun (w , a , d) = (w , a) , d
    left-reorder .Iso.inv ((w , a) , d) = w , a , d
    left-reorder .Iso.sec _ = refl
    left-reorder .Iso.ret _ = refl

    right-reorder : Iso FlagMarks (Σ DiagonalMarks (A ∘ fst))
    right-reorder .Iso.fun (w , a , d) = (w , d) , a
    right-reorder .Iso.inv ((w , d) , a) = w , a , d
    right-reorder .Iso.sec _ = refl
    right-reorder .Iso.ret _ = refl

  forget-diagonal-set-fibres : isOfHLevelFun 2 forget-diagonal
  forget-diagonal-set-fibres = truncated-composite 2 (left-reorder .Iso.fun) fst
    (λ y → isContr→isOfHLevel 2 (isoToEquiv left-reorder .snd .equiv-proof y))
    (λ y → isOfHLevelRespectEquiv 2
      (invEquiv (Fibration.fiberEquiv (D ∘ fst) y)) (set-D (y .fst)))

  forget-axis-set-fibres : isOfHLevelFun 2 forget-axis
  forget-axis-set-fibres = truncated-composite 2 (right-reorder .Iso.fun) fst
    (λ y → isContr→isOfHLevel 2 (isoToEquiv right-reorder .snd .equiv-proof y))
    (λ y → isOfHLevelRespectEquiv 2
      (invEquiv (Fibration.fiberEquiv (A ∘ fst) y)) (set-A (y .fst)))

  axis-forget-set-fibres : isOfHLevelFun 2 axis-forget
  axis-forget-set-fibres w = isOfHLevelRespectEquiv 2
    (invEquiv (Fibration.fiberEquiv A w)) (set-A w)

  diagonal-forget-set-fibres : isOfHLevelFun 2 diagonal-forget
  diagonal-forget-set-fibres w = isOfHLevelRespectEquiv 2
    (invEquiv (Fibration.fiberEquiv D w)) (set-D w)

  MarkedOverlap : Type ℓtotal
  MarkedOverlap = Pushout forget-diagonal forget-axis

  frames-cocone : MarkedOverlap → W
  frames-cocone (inl y) = y .fst
  frames-cocone (inr z) = z .fst
  frames-cocone (push x i) = x .fst

  -- A geometric producer supplies these actual two maps, their actual
  -- flagwise agreement, and their groupoid-fibre bounds.  In particular,
  -- maps to a chosen join presentation are not silently treated as maps
  -- to the projective plane.
  module Polar {P : Type ℓtotal}
    (axis-map : AxisMarks → P)
    (diagonal-map : DiagonalMarks → P)
    (agreement : (w : W) (a : A w) (d : D w)
      → axis-map (w , a) ≡ diagonal-map (w , d))
    (axis-map-groupoid-fibres : isOfHLevelFun 3 axis-map)
    (diagonal-map-groupoid-fibres : isOfHLevelFun 3 diagonal-map) where

    polar-cocone : MarkedOverlap → P
    polar-cocone (inl y) = axis-map y
    polar-cocone (inr z) = diagonal-map z
    polar-cocone (push (w , a , d) i) = agreement w a d i

    axis-beta : polar-cocone ∘ inl ≡ axis-map
    axis-beta = refl

    diagonal-beta : polar-cocone ∘ inr ≡ diagonal-map
    diagonal-beta = refl

    flag-beta : (w : W) (a : A w) (d : D w)
      → cong polar-cocone (push (w , a , d)) ≡ agreement w a d
    flag-beta w a d = refl

    module Assembled = Orbit.Assembly 3 forget-diagonal forget-axis
      (λ y → isOfHLevelSuc 2 (forget-diagonal-set-fibres y))
      (λ z → isOfHLevelSuc 2 (forget-axis-set-fibres z))
      polar-cocone frames-cocone
      axis-map-groupoid-fibres diagonal-map-groupoid-fibres
      (λ w → isOfHLevelSuc 2 (axis-forget-set-fibres w))
      (λ w → isOfHLevelSuc 2 (diagonal-forget-set-fibres w))

    open Assembled public
