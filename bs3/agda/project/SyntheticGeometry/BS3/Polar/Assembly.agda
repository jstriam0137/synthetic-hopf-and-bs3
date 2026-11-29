{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.Assembly where

-- Actual equivariant sphere charts induce actual maps on intrinsic
-- frames.  Their moving totals map to Plane with proved groupoid fibres.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∣_∣ₕ)
open import SyntheticGeometry.TruncatedMaps
import SyntheticGeometry.FamilyRestriction as Restriction
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.FramePlane

module Equivariant {V W : Type₀} (a : V → V) (b : W → W)
  (e : V ≃ W) (commutes : (x : V) → e .fst (a x) ≡ b (e .fst x)) where

  direction-equiv : (x : V) → Frames.Intrinsic.Direction a x
    ≃ Frames.Intrinsic.Direction b (e .fst x)
  direction-equiv x = compEquiv
    (congEquiv (isoToEquiv (Trunc.mapCompIso {n = 4} (equivToIso e))))
    (compPathrEquiv (cong ∣_∣ₕ (commutes x)))

  frame-equiv : Frames.Intrinsic.Frames a ≃ Frames.Intrinsic.Frames b
  frame-equiv = Σ-cong-equiv e direction-equiv

  frame-readback : (x : V) (p : Frames.Intrinsic.Direction a x)
    → frame-equiv .fst (x , p)
      ≡ (e .fst x , cong (Trunc.map (e .fst)) p ∙ cong ∣_∣ₕ (commutes x))
  frame-readback x p = refl

chart-on-frames : {V : Type₀} {a : V → V} (chart : PolarChart V a)
  → Frames.Intrinsic.Frames a ≃ Frames.Intrinsic.Frames (polar-antipode (chart .fst))
chart-on-frames {a = a} (b , e , commutes) = Equivariant.frame-equiv a (polar-antipode b) e commutes

chart-to-plane : {V : Type₀} {a : V → V} → PolarChart V a
  → Frames.Intrinsic.Frames a → Plane
chart-to-plane chart w = polar-frame-plane .fst (chart .fst , chart-on-frames chart .fst w)

module Moving {ℓ : Level} (D : Type ℓ) (groupoid : isGroupoid D)
  (V : D → Type₀) (anti : (d : D) → V d → V d)
  (charts : (d : D) → PolarChart (V d) (anti d)) where

  class : D → polar-base
  class d = charts d .fst

  TotalFrames : Type ℓ
  TotalFrames = Σ D (λ d → Frames.Intrinsic.Frames (anti d))

  private
    frame-family : polar-base → Type₀
    frame-family b = Frames.Intrinsic.Frames (polar-antipode b)

    module R = Restriction.Restriction frame-family class

    charts-total : TotalFrames ≃ Σ D (frame-family ∘ class)
    charts-total = Σ-cong-equiv-snd (λ d → chart-on-frames (charts d))

  marked-map : TotalFrames → Plane
  marked-map (d , w) = chart-to-plane (charts d) w

  marked-map-groupoid-fibres : isOfHLevelFun 3 marked-map
  marked-map-groupoid-fibres = truncated-composite 3
    (R.restriction ∘ charts-total .fst) (polar-frame-plane .fst)
    (truncated-composite 3 (charts-total .fst) R.restriction
      (λ x → isContr→isOfHLevel 3 (charts-total .snd .equiv-proof x))
      (R.restriction-truncated 3 (polar-forget-truncated D groupoid class)))
    (λ x → isContr→isOfHLevel 3 (polar-frame-plane .snd .equiv-proof x))

module Marked {ℓ : Level} (B : Type ℓ) (base-groupoid : isGroupoid B)
  (V : B → Type₀) (anti : (b : B) → V b → V b)
  (M : B → Type₀) (mark-sets : (b : B) → isSet (M b))
  (charts : (b : B) (m : M b) → PolarChart (V b) (anti b)) where

  FramesAt : B → Type₀
  FramesAt b = Frames.Intrinsic.Frames (anti b)

  MarkedFrames : Type ℓ
  MarkedFrames = Σ[ w ∈ Σ B FramesAt ] M (w .fst)

  private
    D = Σ B M
    groupoid-D : isGroupoid D
    groupoid-D = isOfHLevelΣ 3 base-groupoid (λ b → isOfHLevelSuc 2 (mark-sets b))
    module Motion = Moving D groupoid-D (V ∘ fst) (λ d → anti (d .fst))
      (λ d → charts (d .fst) (d .snd))

    reorder : Iso MarkedFrames Motion.TotalFrames
    reorder .Iso.fun ((b , w) , m) = (b , m) , w
    reorder .Iso.inv ((b , m) , w) = (b , w) , m
    reorder .Iso.sec _ = refl
    reorder .Iso.ret _ = refl

  marked-map : MarkedFrames → Plane
  marked-map ((b , w) , m) = chart-to-plane (charts b m) w

  marked-map-groupoid-fibres : isOfHLevelFun 3 marked-map
  marked-map-groupoid-fibres = truncated-composite 3 (reorder .Iso.fun) Motion.marked-map
    (λ x → isContr→isOfHLevel 3 (isoToEquiv reorder .snd .equiv-proof x))
    Motion.marked-map-groupoid-fibres
