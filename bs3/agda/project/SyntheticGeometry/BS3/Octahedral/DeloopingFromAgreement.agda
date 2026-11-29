{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DeloopingFromAgreement where

-- Endpoint assembly for the retained two physical polar maps.  The
-- whole geometric chart agreement is the sole argument of this module;
-- the contraction, fiber bounds, dimensions and all tests are produced.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
import Cubical.HITs.Pushout as P
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected)
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.PolarMaps as Polar
import SyntheticGeometry.BS3.Octahedral.CohomologicalContraction as Contract
import SyntheticGeometry.BS3.BundleLoopCoordinate as LoopCoordinate
import SyntheticGeometry.BS3.Selected.OrbitTorusReading as SelectedCover
import SyntheticGeometry.QuaternionicProjectiveSpace as Projective
open import SyntheticGeometry.BS3.ProjectivePlane using (projective-plane-connected-cover)

module Construction (agreement : Polar.Agreement) where
  module Geometry = F.Delooping.Maps Polar.axis-map Polar.diagonal-map
    (λ w a d → agreement (w , a , d))
    Polar.axis-groupoid-fibres Polar.diagonal-groupoid-fibres
    using (Base; Family; geometric-total; polar-cocone; loops-sphere;
      total-equivalence; total-contractible; family-connected; module Based)
  private
    module Finite = Contract.Maps Polar.diagonal-map agreement using (plane-map; Total; contractible)

    whole-cocone : (x : F.Marks.OrbitOverlap) → Geometry.polar-cocone x ≡ Finite.plane-map x
    whole-cocone (P.inl _) = refl
    whole-cocone (P.inr _) = refl
    whole-cocone (P.push (w , a , d) _) = refl

    whole-frames : (x : F.Marks.OrbitOverlap) → F.Delooping.Marks.frames-cocone x ≡ F.Marks.forget-marks x
    whole-frames (P.inl _) = refl
    whole-frames (P.inr _) = refl
    whole-frames (P.push (w , a , d) _) = refl

  geometric-contractible : isContr Geometry.geometric-total
  geometric-contractible = transport
    (λ i → isContr (P.Pushout (funExt whole-cocone (~ i)) (funExt whole-frames (~ i))))
    Finite.contractible

  BS3 : Type₁
  BS3 = Geometry.Base
  point : BS3
  point = Geometry.Based.base-point
  BS3∙ : Pointed (ℓ-suc ℓ-zero)
  BS3∙ = BS3 , point

  connected : isConnected 2 BS3
  connected = Geometry.Based.base-connected geometric-contractible

  -- Preserve the first native coordinate explicitly.  Its circle-Hopf
  -- total used Cubical's separate S3 HIT coordinate; the public coordinate
  -- below follows the original source's retained HopfStage join basis.
  legacy-loops-sphere : ((point ≡ point) , refl) ≃∙ S₊∙ 3
  legacy-loops-sphere = Geometry.loops-sphere geometric-contractible

  Family : BS3 → Type₁
  Family = Geometry.Family

  total : Type₁
  total = Σ BS3 Family

  geometric-total : Type₁
  geometric-total = Geometry.geometric-total

  total-equivalence : total ≃ geometric-total
  total-equivalence = Geometry.total-equivalence

  total-contractible : isContr total
  total-contractible = Geometry.total-contractible geometric-contractible

  family-connected : (b : BS3) → isConnected 4 (Family b)
  family-connected = Geometry.family-connected

  fiber-point : Family point
  fiber-point = Geometry.Based.fiber-point

  legacy-fiber-sphere : (Family point , fiber-point) ≃∙ S₊∙ 3
  legacy-fiber-sphere = projective-plane-connected-cover

  legacy-loops-transport : (p : point ≡ point)
    → legacy-loops-sphere .fst .fst p ≡ legacy-fiber-sphere .fst .fst (subst Family p fiber-point)
  legacy-loops-transport p = cong (legacy-fiber-sphere .fst .fst)
    (funExt⁻ (Geometry.Based.loops-map geometric-contractible) p)

  fiber-sphere : (Family point , fiber-point) ≃∙ S₊∙ 3
  fiber-sphere = invEquiv∙ SelectedCover.selected-cover

  module Coordinate = LoopCoordinate.Family BS3∙ Family total-contractible
    fiber-point (S₊∙ 3) fiber-sphere
    using (loops; sphere-to-loops; loops-transport; module Legacy)
  loops-sphere : ((point ≡ point) , refl) ≃∙ S₊∙ 3
  loops-sphere = Coordinate.loops
  sphere-to-loops : S₊∙ 3 ≃∙ ((point ≡ point) , refl)
  sphere-to-loops = Coordinate.sphere-to-loops
  loops-transport : (p : point ≡ point)
    → loops-sphere .fst .fst p ≡ fiber-sphere .fst .fst (subst Family p fiber-point)
  loops-transport = Coordinate.loops-transport

  module Legacy = Coordinate.Legacy legacy-fiber-sphere legacy-loops-sphere
    legacy-loops-transport using
      (coordinate-change; old-inverse; forward-comparison; inverse-comparison; pointed-comparison)
  coordinate-change : S₊∙ 3 ≃∙ S₊∙ 3
  coordinate-change = Legacy.coordinate-change
  legacy-inverse-comparison : (x : S₊∙ 3 .fst)
    → invEq (legacy-loops-sphere .fst) (coordinate-change .fst .fst x)
      ≡ sphere-to-loops .fst .fst x
  legacy-inverse-comparison = Legacy.inverse-comparison
  legacy-pointed-comparison :
    ≃∙map (invEquiv∙ legacy-loops-sphere) ∘∙ ≃∙map coordinate-change
      ≡ ≃∙map sphere-to-loops
  legacy-pointed-comparison = Legacy.pointed-comparison

  module Consequences where
    module Quaternionic = Projective.Quaternionic BS3 point loops-sphere
    module Infinite = Quaternionic.Infinite connected
    projective-limit : Quaternionic.HP∞ ≃ BS3
    projective-limit = Infinite.infinity-equiv
