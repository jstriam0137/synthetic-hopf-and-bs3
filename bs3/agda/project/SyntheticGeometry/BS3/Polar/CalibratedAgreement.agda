{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.CalibratedAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Homotopy.Connected
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.Assembly as Assembly
import SyntheticGeometry.BS3.Polar.EndpointMarks as Ends
import SyntheticGeometry.BS3.Polar.TwoMarkedCharts as Two
import SyntheticGeometry.BS3.Polar.OrientedChart as Oriented
import SyntheticGeometry.BS3.Polar.SwitchedMarkedChart as Switched

module Construction {X : Type₀} (a : X → X) (src : Bool → X)
  (move : a (src true) ≡ src false) (connected : isConnected 3 X) where
  module K = Two.Polar Ends.base a src move connected Ends.endpoint Ends.link
  module S = Switched.Construction a src move connected
  Maps = S.Maps

  record Certificate (actual : PolarChart X a) : Type₁ where
    field
      marked : Maps
      action : K.Action marked
      anchored : K.Law marked action
      presents : K.chart marked action ≡ actual

  compare : {left right : PolarChart X a}
    (l : Certificate left) (r : Certificate right)
    → Certificate.marked l ≡ S.switched (Certificate.marked r)
    → (z : Frames.Intrinsic.Frames a)
    → Assembly.chart-to-plane left z ≡ Assembly.chart-to-plane (Oriented.switch right) z
  compare l r same z = sym (cong (λ c → Assembly.chart-to-plane c z) (Certificate.presents l))
    ∙ K.compare (Certificate.marked l) (S.switched (Certificate.marked r)) same
      (Certificate.action l) (S.action (Certificate.marked r) (Certificate.action r))
      (Certificate.anchored l) (S.law (Certificate.marked r) (Certificate.action r) (Certificate.anchored r)) z
    ∙ cong (λ c → Assembly.chart-to-plane c z)
      (S.chart-readback (Certificate.marked r) (Certificate.action r)
        ∙ cong Oriented.switch (Certificate.presents r))

  normalized-compare : {left right : PolarChart X a}
    (l : Certificate left) (r : Certificate right) (ln rn : Maps)
    → Certificate.marked l ≡ ln → Certificate.marked r ≡ rn
    → ln ≡ S.switched rn
    → (z : Frames.Intrinsic.Frames a)
    → Assembly.chart-to-plane left z ≡ Assembly.chart-to-plane (Oriented.switch right) z
  normalized-compare l r ln rn lp rp middle = compare l r
    (lp ∙ middle ∙ sym (cong S.switched rp))
