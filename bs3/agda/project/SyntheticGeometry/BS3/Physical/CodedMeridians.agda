{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CodedMeridians where

-- Assemble the exact radial comparison from a whole angular-graph
-- normalization and its actual physical label readings.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C
import SyntheticGeometry.BS3.Physical.SpokeEdgeReduction as S
import SyntheticGeometry.BS3.Physical.SpokeWires as W
import SyntheticGeometry.BS3.Physical.ThreeRayCones as T
import SyntheticGeometry.BS3.Physical.AngularConeLabels as ConeLabels
import SyntheticGeometry.BS3.Physical.MeridianFromCodes as M
import SyntheticGeometry.BS3.Physical.MixedMeridians as Mixed
import SyntheticGeometry.BS3.Physical.EquatorialMeridianData as RimData
import SyntheticGeometry.BS3.Physical.OuterCone as O
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels; Adjacent)

module Axial {A Z U : Type} (D : R.Diagram ℓ-zero)
  (setA : isSet A) (setZ : isSet Z) (setU : isSet U) (g : U → Z)
  (one : isGroupoid (Jn.join A Z))
  (color : R.Vertices D → Labels Bool A Z)
  (adj : (e : R.Edges D) → Adjacent (color (R.source D e)) (color (R.target D e)))
  (allowed : (a : A) (v : R.Vertices D) → T.Coordinates.Allowed (inl a) (color v))
  (read : R.Realization D → Jn.join Bool U) (code : C.Code D read)
  (incidence : (e : R.Edges D) → S.Adjacent (code (R.source D e) .fst) (code (R.target D e) .fst)) where
  module Label = ConeLabels.Axial {N = Bool} isSetBool setA setZ g
    using (code; label; wire; weight; view)
  module Wires = W.Graph D setU read code incidence using (wires; module Angular; module View)
  module Geometry = M.Geometry setA setZ one (R.source D) (R.target D) color adj inl allowed
    using (module Observation; module Change)
  module Reading (physical : Geometry.Observation.Observer)
    (normalizes : (x : R.Realization D) → read x ≡ Wires.Angular.drawing x)
    (reading-node : (v : R.Vertices D) → normalizes (G.vertex v) ≡ code v .snd)
    (matches : (v : R.Vertices D) → color v ≡ Label.code (code v .fst)) where
    module Normalized = Wires.View.Normalize Label.view normalizes reading-node using (agrees; vertex)
    module Exact = Geometry.Change physical Label.view (λ a u → sym (Jn.push a (g u)))
      (λ v → code v .fst) Wires.wires
      (λ v → Label.label (code v .fst) (matches v))
      (λ e → Label.wire _ _ (matches (R.source D e)) (matches (R.target D e)) (adj e) (Wires.wires e))
      (λ a v → Label.weight a (code v .fst) (matches v) (allowed a v))
      read Normalized.agrees using (comparison; meridian; at-node; module Cone)
    module Fields = Geometry.Observation.Observation using (map; node; edge)
    module Cone = T.Graph setA setZ (R.source D) (R.target D) color adj
      (Fields.map physical) (Fields.node physical) (Fields.edge physical) using (radial)
    abstract
      comparison : (x : R.Realization D)
        → Fields.map physical x ≡ Jn.join→ (λ n → n) Label.view (read x)
      comparison = Exact.comparison
      meridian : (a : A) (x : R.Realization D)
        → Cone.radial (inl a) (allowed a) x
          ≡ comparison x ∙ Mixed.path Label.view (Jn.inl a) (λ u → sym (Jn.push a (g u))) (read x)
      meridian = Exact.meridian
      at-node : (v : R.Vertices D)
        → (comparison (G.vertex v) ∙ cong (Jn.join→ (λ n → n) Label.view) (Normalized.agrees (G.vertex v)))
            ∙ RimData.Rim.vertex Label.view (code v .fst)
          ≡ Fields.node physical v ∙ cong O.Coordinates.ray (Label.label (code v .fst) (matches v))
      at-node = Exact.at-node

module Diagonal {A Z : Type} (D : R.Diagram ℓ-zero)
  (setA : isSet A) (setZ : isSet Z) (one : isGroupoid (Jn.join A Z))
  (color : R.Vertices D → Labels Bool A Z)
  (adj : (e : R.Edges D) → Adjacent (color (R.source D e)) (color (R.target D e)))
  (allowed : (z : Z) (v : R.Vertices D) → T.Coordinates.Allowed (inr z) (color v))
  (read : R.Realization D → Jn.join Bool A) (code : C.Code D read)
  (incidence : (e : R.Edges D) → S.Adjacent (code (R.source D e) .fst) (code (R.target D e) .fst)) where
  view : A → Jn.join A Z
  view = Jn.inl
  module Label = ConeLabels.Diagonal {N = Bool} isSetBool setA setZ
    using (code; label; wire; weight)
  module Wires = W.Graph D setA read code incidence using (wires; module Angular; module View)
  module Geometry = M.Geometry setA setZ one (R.source D) (R.target D) color adj inr allowed
    using (module Observation; module Change)
  module Reading (physical : Geometry.Observation.Observer)
    (normalizes : (x : R.Realization D) → read x ≡ Wires.Angular.drawing x)
    (reading-node : (v : R.Vertices D) → normalizes (G.vertex v) ≡ code v .snd)
    (matches : (v : R.Vertices D) → color v ≡ Label.code (code v .fst)) where
    module Normalized = Wires.View.Normalize view normalizes reading-node using (agrees; vertex)
    module Exact = Geometry.Change physical view (λ z a → Jn.push a z)
      (λ v → code v .fst) Wires.wires
      (λ v → Label.label (code v .fst) (matches v))
      (λ e → Label.wire _ _ (matches (R.source D e)) (matches (R.target D e)) (adj e) (Wires.wires e))
      (λ z v → Label.weight z (code v .fst) (matches v) (allowed z v))
      read Normalized.agrees using (comparison; meridian; at-node; module Cone)
    module Fields = Geometry.Observation.Observation using (map; node; edge)
    module Cone = T.Graph setA setZ (R.source D) (R.target D) color adj
      (Fields.map physical) (Fields.node physical) (Fields.edge physical) using (radial)
    abstract
      comparison : (x : R.Realization D)
        → Fields.map physical x ≡ Jn.join→ (λ n → n) view (read x)
      comparison = Exact.comparison
      meridian : (z : Z) (x : R.Realization D)
        → Cone.radial (inr z) (allowed z) x
          ≡ comparison x ∙ Mixed.path view (Jn.inr z) (λ a → Jn.push a z) (read x)
      meridian = Exact.meridian
      at-node : (v : R.Vertices D)
        → (comparison (G.vertex v) ∙ cong (Jn.join→ (λ n → n) view) (Normalized.agrees (G.vertex v)))
            ∙ RimData.Rim.vertex view (code v .fst)
          ≡ Fields.node physical v ∙ cong O.Coordinates.ray (Label.label (code v .fst) (matches v))
      at-node = Exact.at-node
