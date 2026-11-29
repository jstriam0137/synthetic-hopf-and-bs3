{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.EquatorialMeridianCone where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath; compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.OuterCone as O
import SyntheticGeometry.BS3.Physical.ConeObservers as Obs
import SyntheticGeometry.BS3.Physical.EquatorialMeridianData as D
import SyntheticGeometry.BS3.Physical.MixedMeridians as M

private
  variable ℓ : Level

module Rim {N U Q : Type ℓ} (view : U → Q) where
  open D.Rim {N = N} view public using (F; tag; vertex; line; edge)
  module Graph {V E : Type ℓ} (l r : E → V) (labels : V → N ⊎ U)
    (wires : (e : E) → O.Coordinates.Wire (labels (l e)) (labels (r e))) where
    Domain = G.Graph V E l r
    draw : Domain → Jn.join N U
    draw (G.vertex v) = O.Coordinates.ray (labels v)
    draw (G.edge e i) = O.Coordinates.segment (labels (l e)) (labels (r e)) (wires e) i
    tags : V → N ⊎ Q
    tags v = tag (labels v)
    lines : (e : E) → O.Coordinates.Wire (tags (l e)) (tags (r e))
    lines e = line (labels (l e)) (labels (r e)) (wires e)
    module Observation = Obs.Graph l r tags lines
    module Fields = Observation.Observation
    normalized : Observation.Observer
    Fields.map normalized x = F (draw x)
    Fields.node normalized v = vertex (labels v)
    Fields.edge normalized e = edge (labels (l e)) (labels (r e)) (wires e)

    module Center (q : Q) (m : (u : U) → view u ≡ q) where
      module C = D.Rim.Center {N = N} view q m
      cone : Observation.Cones
      cone = q , (λ v → C.weights (labels v)) ,
        (λ e → C.laws (labels (l e)) (labels (r e)) (wires e))
      section : (x : Domain) → F (draw x) ≡ Jn.inr q
      section = Observation.radial normalized cone
      restrict : (x : Domain) → M.path view q m (draw x) ≡ section x
      restrict (G.vertex v) = C.vertices (labels v)
      restrict (G.edge e i) k j = C.edge-rule (labels (l e)) (labels (r e)) (wires e) k i j
      at-node : (v : V) → restrict (G.vertex v) ≡ C.vertices (labels v)
      at-node v = refl
      for-read : (read : Domain → Jn.join N U) (agrees : (x : Domain) → read x ≡ draw x)
        (x : Domain) → cong F (agrees x) ∙ section x ≡ M.path view q m (read x)
      for-read read agrees x = cong (cong F (agrees x) ∙_) (sym (restrict x))
        ∙ Square→compPath (λ i j → M.path view q m (agrees x i) j)
        ∙ sym (rUnit (M.path view q m (read x)))

    module Comparison (physical : Observation.Observer)
      (read : Domain → Jn.join N U) (agrees : (x : Domain) → read x ≡ draw x) where
      module Bridge = Observation.Compare physical normalized
      compare : (x : Domain) → Fields.map physical x ≡ F (read x)
      compare x = Bridge.homotopy x ∙ sym (cong F (agrees x))
      compares-node : (v : V)
        → (compare (G.vertex v) ∙ cong F (agrees (G.vertex v))) ∙ vertex (labels v)
          ≡ Fields.node physical v
      compares-node v = cong (_∙ vertex (labels v))
        (compPathr-cancel (cong F (agrees (G.vertex v))) (Bridge.homotopy (G.vertex v)))
        ∙ Bridge.at-node v
      compares-radial : (q : Q) (m : (u : U) → view u ≡ q) (x : Domain)
        → compare x ∙ M.path view q m (read x)
          ≡ Observation.radial physical (Center.cone q m) x
      compares-radial q m x =
        cong (compare x ∙_) (sym (Center.for-read q m read agrees x))
        ∙ sym (assoc (Bridge.homotopy x) (sym (cong F (agrees x)))
          (cong F (agrees x) ∙ Center.section q m x))
        ∙ cong (Bridge.homotopy x ∙_)
          (compPathl-cancel (sym (cong F (agrees x))) (Center.section q m x))
        ∙ Bridge.radius (Center.cone q m) x

