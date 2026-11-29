{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MeridianFromCodes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.OuterCone as O
import SyntheticGeometry.BS3.Physical.ConeObservers as Obs
import SyntheticGeometry.BS3.Physical.ConeRelabel as R
import SyntheticGeometry.BS3.Physical.ThreeRayCones as T
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels; Adjacent)
import SyntheticGeometry.BS3.Physical.EquatorialMeridianData as Data
import SyntheticGeometry.BS3.Physical.EquatorialMeridianCone as E
import SyntheticGeometry.BS3.Physical.MixedMeridians as M

private
  variable ℓ : Level

module Geometry {N A D V E S : Type ℓ}
  (set-A : isSet A) (set-D : isSet D) (one : isGroupoid (Jn.join A D))
  (l r : E → V) (colors : V → Labels N A D)
  (adj : (e : E) → Adjacent (colors (l e)) (colors (r e)))
  (pole : S → A ⊎ D) (allowed : (s : S) (v : V) → T.Coordinates.Allowed (pole s) (colors v)) where
  module C = T.Coordinates {N = N} {A = A} {D = D}
  Domain = G.Graph V E l r
  tags : V → N ⊎ Jn.join A D
  tags v = C.tag (colors v)
  wires : (e : E) → O.Coordinates.Wire (tags (l e)) (tags (r e))
  wires e = C.wire (colors (l e)) (colors (r e)) (adj e)
  module Observation = Obs.Graph l r tags wires
  module Fields = Observation.Observation

  module Change {U : Type ℓ} (physical : Observation.Observer)
    (view : U → Jn.join A D)
    (m : (s : S) (u : U) → view u ≡ C.angle (pole s))
    (code : V → N ⊎ U)
    (arr : (e : E) → O.Coordinates.Wire (code (l e)) (code (r e)))
    (labels : (v : V) → tags v ≡ Data.Rim.tag view (code v))
    (lines : (e : E) → R.rewire (labels (l e)) (labels (r e)) (wires e)
      ≡ Data.Rim.line view (code (l e)) (code (r e)) (arr e))
    (weights : (s : S) (v : V)
      → R.move (C.angle (pole s)) (labels v) (C.weight (pole s) (colors v) (allowed s v))
        ≡ Data.Rim.Center.weights view (C.angle (pole s)) (m s) (code v))
    (read : Domain → Jn.join N U)
    (agrees : (x : Domain) → read x ≡ E.Rim.Graph.draw view l r code arr x) where
    module Equator = E.Rim.Graph view l r code arr
    module Target = Equator.Observation.Observation
    module Relabel = R.Change one l r (Fields.map physical) tags wires
      (Fields.node physical) (Fields.edge physical)
      (λ s → C.angle (pole s))
      (λ s v → C.weight (pole s) (colors v) (allowed s v))
      (λ s e → C.lawful set-A set-D (pole s) (colors (l e)) (colors (r e))
        (adj e) (allowed s (l e)) (allowed s (r e)))
      Equator.tags labels Equator.lines lines
      (λ s v → Data.Rim.Center.weights view (C.angle (pole s)) (m s) (code v)) weights
      (λ s e → Data.Rim.Center.laws view (C.angle (pole s)) (m s)
        (code (l e)) (code (r e)) (arr e))
    converted : Equator.Observation.Observer
    Target.map converted = Fields.map physical
    Target.node converted = Relabel.node′
    Target.edge converted = Relabel.edge′
    module Compare = Equator.Comparison converted read agrees
    comparison : (x : Domain) → Fields.map physical x ≡ Data.Rim.F view (read x)
    comparison = Compare.compare
    at-node : (v : V)
      → (comparison (G.vertex v) ∙ cong (Data.Rim.F view) (agrees (G.vertex v)))
          ∙ Data.Rim.vertex view (code v)
        ≡ Fields.node physical v ∙ cong O.Coordinates.ray (labels v)
    at-node v = Compare.compares-node v ∙ Relabel.node-beta v
    module Cone = T.Graph set-A set-D l r colors adj (Fields.map physical)
      (Fields.node physical) (Fields.edge physical)
    meridian : (s : S) (x : Domain)
      → Cone.radial (pole s) (allowed s) x
        ≡ comparison x ∙ M.path view (C.angle (pole s)) (m s) (read x)
    meridian s x = Relabel.radial s x ∙ sym (Compare.compares-radial (C.angle (pole s)) (m s) x)

