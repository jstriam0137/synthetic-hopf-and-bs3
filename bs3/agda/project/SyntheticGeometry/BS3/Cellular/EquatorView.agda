{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.EquatorView where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sum using (inr)
open import Cubical.Data.Unit using (tt)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.EquatorRestriction as E

-- A small view of the existing map. Every field is the original field;
-- the large sorted-cap implementation is not copied at each use site.
module View {ℓ : Level} {S : Type ℓ} (set-S : isSet S)
  (original : P.Presentation ℓ) (set-vertices : isSet (P.Presentation.Vertex original))
  (color : P.Presentation.Vertex original → C.cap_label S)
  (edge-compatible : (e : P.Presentation.Edge original)
    → C.compatible (color (P.Presentation.source original e)) (color (P.Presentation.target original e)))
  (chamber-meets-cap : (t : P.Presentation.Triangle original)
    → C.meets_cap (color (P.Presentation.source original (P.Presentation.first original t)))
      (color (P.Presentation.target original (P.Presentation.first original t)))
      (color (P.Presentation.target original (P.Presentation.last original t)))) where
  raw-diagram : R.Diagram ℓ
  raw-diagram = E.Restrict.raw-diagram set-S original set-vertices color edge-compatible chamber-meets-cap
  colored-diagram : R.Diagram ℓ
  colored-diagram = E.Restrict.colored-diagram set-S original set-vertices color edge-compatible chamber-meets-cap
  color-set : isSet (C.cap_label S)
  color-set = E.Restrict.color-set set-S original set-vertices color edge-compatible chamber-meets-cap
  edge-equivalence : R.Edges raw-diagram ≃ R.Edges colored-diagram
  edge-equivalence = E.Restrict.edge-equivalence set-S original set-vertices color edge-compatible chamber-meets-cap
  module Caps where
    Equator : Type ℓ
    Equator = R.Realization colored-diagram
  module Labels where
    equivalence : R.Realization raw-diagram ≃ Caps.Equator
    equivalence = E.Restrict.Labels.equivalence set-S original set-vertices color edge-compatible chamber-meets-cap
    vertex-beta : (v : R.Vertices raw-diagram) → equivalence .fst (G.vertex v) ≡ G.vertex v
    vertex-beta = E.Restrict.Labels.vertex-beta set-S original set-vertices color edge-compatible chamber-meets-cap
  equivalence : R.Realization raw-diagram ≃ Caps.Equator
  equivalence = E.Restrict.equivalence set-S original set-vertices color edge-compatible chamber-meets-cap
  relabel-beta : (x : R.Realization raw-diagram) → Labels.equivalence .fst x ≡ equivalence .fst x
  relabel-beta = E.Restrict.relabel-beta set-S original set-vertices color edge-compatible chamber-meets-cap
  vertex-beta : (v : R.Vertices raw-diagram) → equivalence .fst (G.vertex v) ≡ G.vertex v
  vertex-beta = E.Restrict.vertex-beta set-S original set-vertices color edge-compatible chamber-meets-cap
  relabel-vertex : (v : R.Vertices raw-diagram)
    → relabel-beta (G.vertex v) ∙ vertex-beta v ≡ Labels.vertex-beta v
  relabel-vertex = E.Restrict.relabel-vertex set-S original set-vertices color edge-compatible chamber-meets-cap
