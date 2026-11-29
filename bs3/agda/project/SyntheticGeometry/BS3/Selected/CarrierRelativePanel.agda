{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierRelativePanel where

-- The two caps are produced in the actual circle before mapping it into
-- the sphere.  Global restriction retains complete normalized columns
-- and their chosen left boundary paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
import SyntheticGeometry.BS3.Selected.ProjectiveSquare as Circle
import SyntheticGeometry.BS3.Selected.CarrierColumns as Carrier
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges
import SyntheticGeometry.BS3.Selected.JoinPanels as Panels
import SyntheticGeometry.BS3.Selected.JoinPanelMap as PanelMap
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U

module Source (input : Signed.Info not) where
  module D = Carrier.Draw Bool not (input .fst)
    using (Q; circle-shape; circle-column)

  leg : Bool → J.inl {B = Bool} true ≡ J.inl false
  leg b = J.push true b ∙ sym (J.push false b)

  north-mark : sym (input .fst (J.inl true)) ≡ leg true
  north-mark = cong sym (input .snd true)
    ∙ symDistr (J.push false true) (sym (J.push true true))
  south-mark : input .fst (J.inl false) ≡ leg false
  south-mark = input .snd false
  reflected-mark : (b : Bool)
    → sym (J.push false (not b) ∙ sym (J.push true (not b))) ≡ leg (not b)
  reflected-mark b = symDistr (J.push false (not b)) (sym (J.push true (not b)))

  circle-native : (b : Bool) → R.Oriented (leg true) (leg false) (leg b) (leg (not b))
  circle-native b = Edges.change north-mark south-mark refl (reflected-mark b)
    (Longitude.read (D.circle-column b) true false)

  square-prop : (b : Bool)
    → isProp (R.Oriented (leg true) (leg false) (leg b) (leg (not b)))
  square-prop b = isOfHLevelPathP' 1 (Circle.groupoid-square two-point-origin _ _) _ _

  north-cap : circle-native true ≡ R.vertical (leg true) (leg false)
  north-cap = square-prop true _ _
  south-cap : circle-native false ≡ R.horizontal (leg true) (leg false)
  south-cap = square-prop false _ _

  module Image {ℓ : Level} {X : Type ℓ} (f : D.Q → X) where
    section : (b : Bool) → R.Oriented (cong f (leg true)) (cong f (leg false))
      (cong f (leg b)) (cong f (leg (not b)))
    section b = R.map-square f (circle-native b)
    mapped-north-cap : section true ≡ R.vertical (cong f (leg true)) (cong f (leg false))
    mapped-north-cap = cong (R.map-square f) north-cap
      ∙ R.Mapping.vertical-cap f (leg true) (leg false)
    mapped-south-cap : section false ≡ R.horizontal (cong f (leg true)) (cong f (leg false))
    mapped-south-cap = cong (R.map-square f) south-cap
      ∙ R.Mapping.horizontal-cap f (leg true) (leg false)

module Global (input : Signed.Info not) (B : Type₀) where
  module P = Sweep.Motion Bool not (input .fst) B
    using (Q; Sphere; plane; mirror; shape; shared; columns; relative;
      full-restriction; module Glue; module Hemisphere)
  module L = Longitude.Construction input B using (normalized-column)

  SquareAt : P.Q → Type₀
  SquareAt q = R.Oriented (U.arc (J.inl true)) (U.arc (J.inl false))
    (U.arc q) (U.arc (P.mirror q))
  left : (b : Bool) → SquareAt (J.inl b)
  left b = L.normalized-column (J.inl b) (P.shared b)
  module Target = Panels.Cones SquareAt left
  module Mapping = PanelMap.Mapping (λ q → O.Column (P.shape q)) P.shared
    SquareAt left L.normalized-column (λ b → refl)
    using (relative; panel; preserves-restriction)

  relative : Target.Relative
  relative = Mapping.relative P.relative
  section : (q : P.Q) → SquareAt q
  section = relative .fst
  at-left : (b : Bool) → section (J.inl b) ≡ left b
  at-left = relative .snd
  full-restriction : (k : B) → Target.restrict relative k
    ≡ Mapping.panel k (P.Hemisphere.disk k , P.Hemisphere.disk-equator k)
  full-restriction = Mapping.preserves-restriction P.relative
    (λ k → P.Hemisphere.disk k , P.Hemisphere.disk-equator k) P.full-restriction

