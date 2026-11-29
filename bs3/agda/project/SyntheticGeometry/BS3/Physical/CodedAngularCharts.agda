{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CodedAngularCharts where

-- Compose the complete coded-meridian comparison with the retained
-- mixed angular chart before specializing to a finite flag geometry.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C
import SyntheticGeometry.BS3.Physical.SpokeEdgeReduction as S
import SyntheticGeometry.BS3.Physical.ThreeRayCones as T
import SyntheticGeometry.BS3.Physical.CodedMeridians as M
import SyntheticGeometry.BS3.Physical.MixedAngularCharts as Mixed
import SyntheticGeometry.BS3.Physical.NormalCodeEquation as Normal
import SyntheticGeometry.BS3.Physical.NormalLabelReadings as LabelPaths
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.OuterCone as O
import SyntheticGeometry.BS3.Polar.JoinMaps as Join
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels; Adjacent; Space; ray)

private
  cancel-middle : {Y : Type} {x y z w : Y} (p : x ≡ y) (q : y ≡ z) (r : y ≡ w)
    → (p ∙ q) ∙ (sym q ∙ r) ≡ p ∙ r
  cancel-middle p q r = sym (assoc p q (sym q ∙ r))
    ∙ cong (p ∙_) (assoc q (sym q) r ∙ cong (_∙ r) (rCancel q) ∙ sym (lUnit r))

module Axial {A Z U : Type} (D : R.Diagram ℓ-zero)
  (setA : isSet A) (setZ : isSet Z) (setU : isSet U) (e : U ≃ Z)
  (one : isGroupoid (Jn.join A Z))
  (color : R.Vertices D → Labels Bool A Z)
  (adj : (d : R.Edges D) → Adjacent (color (R.source D d)) (color (R.target D d)))
  (allowed : (a : A) (v : R.Vertices D) → T.Coordinates.Allowed (inl a) (color v))
  (read : R.Realization D → Jn.join Bool U) (code : C.Code D read)
  (incidence : (d : R.Edges D) → S.Adjacent (code (R.source D d) .fst) (code (R.target D d) .fst)) where
  module Core = M.Axial D setA setZ setU (e .fst) one color adj allowed read code incidence
    using (module Geometry; module Wires; module Label; module Reading)
  module Chart = Mixed.Axis {A = A} e read using (chart; change; rim; axial; rim-normal; rim-transverse; include)
  outer : Jn.join Bool U → Space Bool A Z
  outer z = Chart.change (Join.twist .fst (Jn.inr z))
  abstract
    rim-normal-path : (b : Bool) (z : Jn.join Bool U) (p : z ≡ Jn.inl b)
      → sym (Chart.rim z) ∙ cong Chart.include p ≡ cong outer p
    rim-normal-path b z p = J
      (λ z p → sym (Chart.rim z) ∙ cong Chart.include (sym p) ≡ cong outer (sym p))
      (cong (λ h → sym h ∙ refl) (Chart.rim-normal b) ∙ sym (rUnit refl)) (sym p)
  module Reading (physical : Core.Geometry.Observation.Observer)
    (normalizes : (x : R.Realization D) → read x ≡ Core.Wires.Angular.drawing x)
    (reading-node : (v : R.Vertices D) → normalizes (G.vertex v) ≡ code v .snd)
    (matches : (v : R.Vertices D) → color v ≡ Core.Label.code (code v .fst)) where
    module Exact = Core.Reading physical normalizes reading-node matches using (comparison; meridian; at-node; module Fields; module Cone; module Normalized)
    open Chart public using (chart)
    abstract
      rim : (x : R.Realization D) → Exact.Fields.map physical x ≡ chart (Jn.inr x)
      rim x = Exact.comparison x ∙ Chart.rim (read x)
      meridian : (a : A) (x : R.Realization D)
        → Exact.Cone.radial (inl a) (allowed a) x ≡ rim x ∙ cong chart (sym (Jn.push a x))
      meridian a x = Exact.meridian a x
        ∙ cong (Exact.comparison x ∙_) (sym (Chart.axial a x))
        ∙ assoc (Exact.comparison x) (Chart.rim (read x)) (cong chart (sym (Jn.push a x)))
      rim-readback : (x : R.Realization D) → rim x ≡ Exact.comparison x ∙ Chart.rim (read x)
      rim-readback x = refl
    open Exact public using (at-node)
    normal-tail : (x : R.Realization D) (b : Bool) → read x ≡ Jn.inl b → chart (Jn.inr x) ≡ Jn.inl b
    normal-tail x b reading = sym (Chart.rim (read x)) ∙ cong Chart.include reading
    canonical-tail : (x : R.Realization D) (b : Bool) → read x ≡ Jn.inl b → chart (Jn.inr x) ≡ Jn.inl b
    canonical-tail x b reading = cong outer reading
    abstract
      normal-tail-readback : (x : R.Realization D) (b : Bool) (reading : read x ≡ Jn.inl b)
        → normal-tail x b reading ≡ cong outer reading
      normal-tail-readback x b reading = rim-normal-path b (read x) reading
    abstract
      normal-mark : (v : R.Vertices D) (b : Bool) (tag : code v .fst ≡ inl b)
        (reading : read (G.vertex v) ≡ Jn.inl b)
        (calibrates : reading ≡ code v .snd ∙ cong Fan.Coordinates.ray tag)
        (point : Exact.Fields.map physical (G.vertex v) ≡ ray (color v))
        (color-mark : color v ≡ inl b)
        (node-beta : Exact.Fields.node physical v ≡ point ∙ T.Coordinates.node (color v))
        → rim (G.vertex v) ∙ normal-tail (G.vertex v) b reading ≡ point ∙ cong ray color-mark
      normal-mark v b tag reading calibrates point color-mark node-beta =
        cong (_∙ normal-tail (G.vertex v) b reading) (rim-readback (G.vertex v))
        ∙ cancel-middle (Exact.comparison (G.vertex v)) (Chart.rim (read (G.vertex v))) (cong Chart.include reading)
        ∙ cong (Exact.comparison (G.vertex v) ∙_) (cong (cong Chart.include) calibrates)
        ∙ Normal.Equation.normal Core.Label.view (read (G.vertex v)) (Exact.Fields.map physical (G.vertex v))
            (T.Coordinates.tag (color v)) (Exact.comparison (G.vertex v)) (Exact.Fields.node physical v)
            (code v .fst) b tag (Core.Label.label (code v .fst) (matches v)) (code v .snd)
            (Exact.Normalized.agrees (G.vertex v)) (Exact.Normalized.vertex v) (Exact.at-node v)
        ∙ cong (Exact.Fields.node physical v ∙_) (cong (cong O.Coordinates.ray)
            (LabelPaths.Axial.normal setA setZ (e .fst) (code v .fst) b tag (matches v) color-mark))
        ∙ cong (_∙ cong O.Coordinates.ray (cong T.Coordinates.tag color-mark)) node-beta
        ∙ sym (assoc point (T.Coordinates.node (color v)) (cong O.Coordinates.ray (cong T.Coordinates.tag color-mark)))
        ∙ cong (point ∙_) (LabelPaths.normal-node (color v) b color-mark)
    module Radius
      (radial : (a : A) (x : R.Realization D) → Exact.Fields.map physical x ≡ Jn.inr (Jn.inl a))
      (readback : (a : A) (x : R.Realization D) → radial a x ≡ Exact.Cone.radial (inl a) (allowed a) x) where
      abstract
        comparison : (a : A) (x : R.Realization D) → radial a x ≡ rim x ∙ cong chart (sym (Jn.push a x))
        comparison a x = readback a x ∙ meridian a x
        unit-comparison : (a : A) (x : R.Realization D)
          → radial a x ∙ refl ≡ rim x ∙ cong chart (sym (Jn.push a x))
        unit-comparison a x = sym (rUnit (radial a x)) ∙ comparison a x

module Diagonal {A Z : Type} (D : R.Diagram ℓ-zero)
  (setA : isSet A) (setZ : isSet Z) (one : isGroupoid (Jn.join A Z))
  (color : R.Vertices D → Labels Bool A Z)
  (adj : (d : R.Edges D) → Adjacent (color (R.source D d)) (color (R.target D d)))
  (allowed : (z : Z) (v : R.Vertices D) → T.Coordinates.Allowed (inr z) (color v))
  (read : R.Realization D → Jn.join Bool A) (code : C.Code D read)
  (incidence : (d : R.Edges D) → S.Adjacent (code (R.source D d) .fst) (code (R.target D d) .fst)) where
  module Core = M.Diagonal D setA setZ one color adj allowed read code incidence
    using (module Geometry; module Wires; module Label; module Reading)
  module Chart = Mixed.Diagonal {D = Z} read using (chart; change; rim; diagonal; rim-normal; rim-transverse; include)
  outer : Jn.join Bool A → Space Bool A Z
  outer z = Chart.change (Join.twist .fst (Jn.inr z))
  abstract
    rim-normal-path : (b : Bool) (z : Jn.join Bool A) (p : z ≡ Jn.inl b)
      → sym (Chart.rim z) ∙ cong Chart.include p ≡ cong outer p
    rim-normal-path b z p = J
      (λ z p → sym (Chart.rim z) ∙ cong Chart.include (sym p) ≡ cong outer (sym p))
      (cong (λ h → sym h ∙ refl) (Chart.rim-normal b) ∙ sym (rUnit refl)) (sym p)
  module Reading (physical : Core.Geometry.Observation.Observer)
    (normalizes : (x : R.Realization D) → read x ≡ Core.Wires.Angular.drawing x)
    (reading-node : (v : R.Vertices D) → normalizes (G.vertex v) ≡ code v .snd)
    (matches : (v : R.Vertices D) → color v ≡ Core.Label.code (code v .fst)) where
    module Exact = Core.Reading physical normalizes reading-node matches using (comparison; meridian; at-node; module Fields; module Cone; module Normalized)
    open Chart public using (chart)
    abstract
      rim : (x : R.Realization D) → Exact.Fields.map physical x ≡ chart (Jn.inr x)
      rim x = Exact.comparison x ∙ Chart.rim (read x)
      meridian : (z : Z) (x : R.Realization D)
        → Exact.Cone.radial (inr z) (allowed z) x ≡ rim x ∙ cong chart (sym (Jn.push z x))
      meridian z x = Exact.meridian z x
        ∙ cong (Exact.comparison x ∙_) (sym (Chart.diagonal z x))
        ∙ assoc (Exact.comparison x) (Chart.rim (read x)) (cong chart (sym (Jn.push z x)))
      rim-readback : (x : R.Realization D) → rim x ≡ Exact.comparison x ∙ Chart.rim (read x)
      rim-readback x = refl
    open Exact public using (at-node)
    normal-tail : (x : R.Realization D) (b : Bool) → read x ≡ Jn.inl b → chart (Jn.inr x) ≡ Jn.inl b
    normal-tail x b reading = sym (Chart.rim (read x)) ∙ cong Chart.include reading
    canonical-tail : (x : R.Realization D) (b : Bool) → read x ≡ Jn.inl b → chart (Jn.inr x) ≡ Jn.inl b
    canonical-tail x b reading = cong outer reading
    abstract
      normal-tail-readback : (x : R.Realization D) (b : Bool) (reading : read x ≡ Jn.inl b)
        → normal-tail x b reading ≡ cong outer reading
      normal-tail-readback x b reading = rim-normal-path b (read x) reading
    abstract
      normal-mark : (v : R.Vertices D) (b : Bool) (tag : code v .fst ≡ inl b)
        (reading : read (G.vertex v) ≡ Jn.inl b)
        (calibrates : reading ≡ code v .snd ∙ cong Fan.Coordinates.ray tag)
        (point : Exact.Fields.map physical (G.vertex v) ≡ ray (color v))
        (color-mark : color v ≡ inl b)
        (node-beta : Exact.Fields.node physical v ≡ point ∙ T.Coordinates.node (color v))
        → rim (G.vertex v) ∙ normal-tail (G.vertex v) b reading ≡ point ∙ cong ray color-mark
      normal-mark v b tag reading calibrates point color-mark node-beta =
        cong (_∙ normal-tail (G.vertex v) b reading) (rim-readback (G.vertex v))
        ∙ cancel-middle (Exact.comparison (G.vertex v)) (Chart.rim (read (G.vertex v))) (cong Chart.include reading)
        ∙ cong (Exact.comparison (G.vertex v) ∙_) (cong (cong Chart.include) calibrates)
        ∙ Normal.Equation.normal (Jn.inl {A = A} {B = Z}) (read (G.vertex v)) (Exact.Fields.map physical (G.vertex v))
            (T.Coordinates.tag (color v)) (Exact.comparison (G.vertex v)) (Exact.Fields.node physical v)
            (code v .fst) b tag (Core.Label.label (code v .fst) (matches v)) (code v .snd)
            (Exact.Normalized.agrees (G.vertex v)) (Exact.Normalized.vertex v) (Exact.at-node v)
        ∙ cong (Exact.Fields.node physical v ∙_) (cong (cong O.Coordinates.ray)
            (LabelPaths.Diagonal.normal setA setZ (code v .fst) b tag (matches v) color-mark))
        ∙ cong (_∙ cong O.Coordinates.ray (cong T.Coordinates.tag color-mark)) node-beta
        ∙ sym (assoc point (T.Coordinates.node (color v)) (cong O.Coordinates.ray (cong T.Coordinates.tag color-mark)))
        ∙ cong (point ∙_) (LabelPaths.normal-node (color v) b color-mark)
    module Radius
      (radial : (z : Z) (x : R.Realization D) → Exact.Fields.map physical x ≡ Jn.inr (Jn.inr z))
      (readback : (z : Z) (x : R.Realization D) → radial z x ≡ Exact.Cone.radial (inr z) (allowed z) x) where
      abstract
        comparison : (z : Z) (x : R.Realization D) → radial z x ≡ rim x ∙ cong chart (sym (Jn.push z x))
        comparison z x = readback z x ∙ meridian z x
        unit-comparison : (z : Z) (x : R.Realization D)
          → radial z x ∙ refl ≡ rim x ∙ cong chart (sym (Jn.push z x))
        unit-comparison z x = sym (rUnit (radial z x)) ∙ comparison z x
