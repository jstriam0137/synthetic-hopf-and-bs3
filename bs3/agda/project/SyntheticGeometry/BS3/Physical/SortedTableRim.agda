{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SortedTableRim where

-- Restriction of the retained table radius to the equator.  The complete
-- table observer is compared in the actual base graph, whose produced
-- groupoid bound calibrates the comparison to the literal inclusion seam.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath; compPathlEquiv)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.SplitCapTables as Setup
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as B
import SyntheticGeometry.BS3.Physical.CompositeTableEdges as Composite
import SyntheticGeometry.BS3.Physical.ChamberConeRestriction as Restrict
import SyntheticGeometry.BS3.Physical.SortedRim as Rim
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Flags {ℓ : Level} {S V E : Type ℓ}
  (l r : E → V) (X D : S → Type ℓ) (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type ℓ)
  (e₀ e₁ e₂ : (s : S) → T s → E ⊎ D s)
  (p₀₁ : (s : S) (t : T s) → G.FilterGraph.start l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₂ s t))
  (p₁₂ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₁ s t))
  (p₂₃ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₁ s t) ≡ G.FilterGraph.finish l r (a s) (b s) (e₂ s t)) where
  module Tables = Setup.Flags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    using (whole; module Caps; module Cap; module Whole)
  module Geometry = Rim.Geometry l r X D a b using (rim; part; included)
  equator : R.Diagram ℓ
  R.Vertices equator = V
  R.Edges equator = E
  R.source equator = l
  R.target equator = r
  module Equatorial = B.Tables equator Tables.whole using (View; Full; route; observer; module View; module Colored)
  table : F.Morphism equator Tables.whole
  F.vertices table = inl
  F.edges table = inl
  F.left table e = refl
  F.right table e = refl
  observation : Equatorial.View table
  observation = record
    { map = Geometry.rim
    ; node = λ v → refl
    ; edge = λ e → Square→compPath
      (λ i j → doubleCompPath-filler refl (G.edge (inl e)) refl j i) }
  full : Equatorial.Full
  full = table , observation

  module Cap (s : S) where
    module Chain = Composite.Chain equator (Tables.Cap.cap s) Tables.whole using (full)
    inclusion : F.Morphism equator (Tables.Cap.cap s)
    F.vertices inclusion = inl
    F.edges inclusion = inl
    F.left inclusion e = refl
    F.right inclusion e = refl
    read : (x : R.Realization equator) → F.realize inclusion x ≡ Geometry.part s x
    read (G.vertex v) = refl
    read (G.edge e i) j = doubleCompPath-filler refl (G.edge (inl e)) refl (~ j) i
    regional : Equatorial.Full
    regional = Chain.full (Tables.Cap.cap-full s) inclusion

    module Compare (setV : isSet Tables.Whole.Vertex) where
      table-path : regional .fst ≡ table
      table-path = F.morphism-path setV _ _ (λ v → refl) (λ e → refl)
      full-path : regional ≡ full
      full-path = Equatorial.route regional full table-path
      path : (x : R.Realization equator) → Equatorial.observer regional x ≡ Geometry.rim x
      path x = cong (λ z → Equatorial.observer z x) full-path
      path-vertex : (v : V) → path (G.vertex v) ≡ refl
      path-vertex v = rUnit (path (G.vertex v))
        ∙ Square→compPath (λ i j → Equatorial.View.node (full-path i .snd) v j)
        ∙ sym (lUnit refl)
      actual : (x : R.Realization equator) → Equatorial.observer regional x ≡ Geometry.rim x
      actual x = cong (Tables.Caps.include-cap-graph s) (read x) ∙ Geometry.included s x
      calibrated : isGroupoid Tables.Caps.Whole.Union → (x : R.Realization equator) → path x ≡ actual x
      calibrated one (G.vertex v) = path-vertex v ∙ rUnit refl
      calibrated one (G.edge e i) = isProp→PathP (λ i → one
        (Equatorial.observer regional (G.edge e i)) (Geometry.rim (G.edge e i))
        (path (G.edge e i)) (actual (G.edge e i)))
        (calibrated one (G.vertex (l e))) (calibrated one (G.vertex (r e))) i

  module Colored {N A Z : Type ℓ} (setA : isSet A) (setZ : isSet Z)
    (setV : isSet Tables.Whole.Vertex) (one : isGroupoid Tables.Caps.Whole.Union)
    (color : Tables.Whole.Vertex → Labels N A Z)
    (adj : (e : Tables.Whole.Edge)
      → Adjacent (color (Tables.Whole.source e)) (color (Tables.Whole.target e))) where
    module EquatorColor = Equatorial.Colored setA setZ color adj
      using (graph; center; radius; transports; Allowed; module Codes; module Image; module Cone)
    module CapColor (s : S) = B.Tables.Colored (Tables.Cap.cap s) Tables.whole setA setZ color adj
      using (radius)
    module At (pole : S → A ⊎ Z)
      (ok : (s : S) (v : V ⊎ X s)
        → EquatorColor.Allowed (pole s) (color (Tables.Caps.VertexSeeds.number-seed s v))) where
      radial : (s : S) (x : Tables.Caps.Cap.Union s)
        → EquatorColor.graph (Tables.Caps.include-cap-graph s x) ≡ EquatorColor.center (pole s)
      radial s = CapColor.radius s (Tables.Cap.cap-full s) (pole s) (ok s)
      equatorial : (s : S) (x : R.Realization equator)
        → EquatorColor.graph (Geometry.rim x) ≡ EquatorColor.center (pole s)
      equatorial s = EquatorColor.radius full (pole s) (λ v → ok s (inl v))
      module Regional (s : S) where
        module Compare = Cap.Compare s setV using (full-path; path; actual; calibrated)
        module Restriction = Restrict.Restriction setA setZ equator (Tables.Cap.cap s) Tables.whole
          setV color adj (Tables.Cap.cap-full s) (Cap.inclusion s) (pole s) (ok s) using (restriction)
        same-radius : (x : R.Realization equator)
          → cong EquatorColor.graph (Compare.actual x) ∙ equatorial s x
            ≡ radial s (F.realize (Cap.inclusion s) x)
        same-radius x = cong (λ p → cong EquatorColor.graph p ∙ equatorial s x) (sym (Compare.calibrated one x))
          ∙ EquatorColor.transports (Cap.regional s) full Compare.full-path (pole s) (pole s) refl
              (λ v → ok s (inl v)) (λ v → ok s (inl v)) x
          ∙ sym (rUnit (EquatorColor.radius (Cap.regional s) (pole s) (λ v → ok s (inl v)) x))
          ∙ sym (Restriction.restriction one x)
        naturality : (x : R.Realization equator)
          → cong EquatorColor.graph (cong (Tables.Caps.include-cap-graph s) (Cap.read s x))
              ∙ radial s (Geometry.part s x) ≡ radial s (F.realize (Cap.inclusion s) x)
        naturality x = Square→compPath (λ i j → radial s (Cap.read s x i) j)
          ∙ sym (rUnit (radial s (F.realize (Cap.inclusion s) x)))
        included : (x : R.Realization equator)
          → cong EquatorColor.graph (Geometry.included s x) ∙ equatorial s x ≡ radial s (Geometry.part s x)
        included x = invEq (congEquiv (compPathlEquiv p))
          (assoc p q (equatorial s x)
            ∙ cong (_∙ equatorial s x) (sym (cong-∙ EquatorColor.graph
              (cong (Tables.Caps.include-cap-graph s) (Cap.read s x)) (Geometry.included s x)))
            ∙ same-radius x ∙ sym (naturality x))
          where
          p = cong EquatorColor.graph (cong (Tables.Caps.include-cap-graph s) (Cap.read s x))
          q = cong EquatorColor.graph (Geometry.included s x)
      transfers : (s : S) (x : R.Realization equator)
        → cong EquatorColor.graph (sym (Geometry.included s x)) ∙ radial s (Geometry.part s x) ≡ equatorial s x
      transfers s x = cong (cong EquatorColor.graph (sym (Geometry.included s x)) ∙_)
          (sym (Regional.included s x))
        ∙ assoc (cong EquatorColor.graph (sym (Geometry.included s x)))
            (cong EquatorColor.graph (Geometry.included s x)) (equatorial s x)
        ∙ cong (_∙ equatorial s x) (lCancel (cong EquatorColor.graph (Geometry.included s x)))
        ∙ sym (lUnit (equatorial s x))
