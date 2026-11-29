{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.ChamberConeRestriction where

-- A table morphism is first restricted on edges and then its endpoint
-- functions are moved through a path of graph diagrams.  Transporting the
-- COMPLETE observer carries every chosen dart square.  The correction is
-- a base-graph homotopy with a proved constant vertex reading; no paths in
-- the outer join are truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as B
import SyntheticGeometry.BS3.Physical.CompositeTableEdges as Composite
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Cone
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

private
  cancel-right : ∀ {ℓ} {X : Type ℓ} {a b c : X}
    (p q : a ≡ b) (r : b ≡ c) → p ∙ r ≡ q ∙ r → p ≡ q
  cancel-right p q r e = rUnit p ∙ cong (p ∙_) (sym (rCancel r))
    ∙ assoc p r (sym r) ∙ cong (_∙ sym r) e ∙ sym (assoc q r (sym r))
    ∙ cong (q ∙_) (rCancel r) ∙ sym (rUnit q)

  compare-radii : ∀ {ℓ} {X : Type ℓ} {x y z : X}
    (p q : x ≡ y) (r : x ≡ z) (u v : y ≡ z)
    → p ∙ u ≡ r → q ∙ v ≡ r → (sym p ∙ q) ∙ v ≡ u
  compare-radii p q r u v pu qv = sym (assoc (sym p) q v)
    ∙ cong (sym p ∙_) qv ∙ cong (sym p ∙_) (sym pu)
    ∙ assoc (sym p) p u ∙ cong (_∙ u) (lCancel p) ∙ sym (lUnit u)

module Restriction {ℓ : Level} {N A D : Type ℓ}
  (setA : isSet A) (setD : isSet D)
  (Small Middle Large : R.Diagram ℓ) (set-large : isSet (R.Vertices Large))
  (color : R.Vertices Large → Labels N A D)
  (adj : (e : R.Edges Large)
    → Adjacent (color (R.source Large e)) (color (R.target Large e)))
  (b : B.Tables.Full Middle Large) (c : F.Morphism Small Middle)
  (pole : A ⊎ D)
  (ok : (v : R.Vertices Middle)
    → Cone.Coordinates.Allowed pole (color (F.vertices (b .fst) v))) where
  module Before = B.Tables Middle Large
    using (Full; observer; module View)
  module After = B.Tables Small Large
    using (Full; View; observer; route; module View)
  module BeforeColor = B.Tables.Colored Middle Large setA setD color adj
    using (graph; radius; center; Allowed)
  module AfterColor = B.Tables.Colored Small Large setA setD color adj
    using (radius; transports)
  module Chain = Composite.Chain Small Middle Large
    using (table; full; observer-readback)

  graph : R.Realization Large → Space N A D
  graph = BeforeColor.graph
  center : Space N A D
  center = BeforeColor.center pole

  Element : R.Diagram ℓ → Type ℓ
  Element X = Σ[ a ∈ B.Tables.Full X Large ]
    ((v : R.Vertices X) → Cone.Coordinates.Allowed pole (color (F.vertices (a .fst) v)))
  radial : (X : R.Diagram ℓ) (a : Element X) (x : R.Realization X)
    → graph (B.Tables.observer X Large (a .fst) x) ≡ center
  radial X a = B.Tables.Colored.radius X Large setA setD color adj (a .fst) pole (a .snd)

  MiddleAt : (R.Edges Small → R.Vertices Middle)
    → (R.Edges Small → R.Vertices Middle) → R.Diagram ℓ
  R.Vertices (MiddleAt s t) = R.Vertices Middle
  R.Edges (MiddleAt s t) = R.Edges Small
  R.source (MiddleAt s t) = s
  R.target (MiddleAt s t) = t

  diagrams : I → R.Diagram ℓ
  diagrams i = MiddleAt (λ e → F.left c e i) (λ e → F.right c e i)

  forget : R.Realization (diagrams i1) → R.Realization Middle
  forget (G.vertex v) = G.vertex v
  forget (G.edge e i) = G.edge (F.edges c e) i

  restricted-table : F.Morphism (diagrams i1) Large
  F.vertices restricted-table = F.vertices (b .fst)
  F.edges restricted-table e = F.edges (b .fst) (F.edges c e)
  F.left restricted-table e = F.left (b .fst) (F.edges c e)
  F.right restricted-table e = F.right (b .fst) (F.edges c e)

  restricted-view : B.Tables.View (diagrams i1) Large restricted-table
  restricted-view = record
    { map = Before.observer b ∘ forget
    ; node = Before.View.node (b .snd)
    ; edge = λ e → Before.View.edge (b .snd) (F.edges c e) }
  last : Element (diagrams i1)
  last = (restricted-table , restricted-view) , ok

  edge-restriction : (x : R.Realization (diagrams i1))
    → BeforeColor.radius b pole ok (forget x) ≡ radial (diagrams i1) last x
  edge-restriction (G.vertex v) = refl
  edge-restriction (G.edge e i) = refl

  moving : (i : I) → Element (diagrams i)
  moving i = transport-filler (λ j → Element (diagrams (~ j))) last (~ i)
  first : Element (diagrams i0)
  first = moving i0

  -- The extra i=0 face gives literal edges at the strict end; at i=1
  -- this is exactly the native double-composition graph functor.
  move : (i : I) → R.Realization Small → R.Realization (diagrams i)
  move i (G.vertex v) = G.vertex (F.vertices c v)
  move i (G.edge e j) = hcomp
    (λ k → λ
      { (j = i0) → G.vertex (F.left c e (i ∧ ~ k))
      ; (j = i1) → G.vertex (F.right c e (i ∧ ~ k))
      ; (i = i0) → G.edge e j }) (G.edge e j)

  forget-move : (x : R.Realization Small) → forget (move i1 x) ≡ F.realize c x
  forget-move (G.vertex v) = refl
  forget-move (G.edge e i) j = cong-∙∙ forget
    (cong G.vertex (F.left c e)) (G.edge e) (sym (cong G.vertex (F.right c e))) j i

  first-table : F.Morphism Small Large
  F.vertices first-table v = F.vertices (first .fst .fst) (F.vertices c v)
  F.edges first-table = F.edges (first .fst .fst)
  F.left first-table = F.left (first .fst .fst)
  F.right first-table = F.right (first .fst .fst)
  first-view : After.View first-table
  first-view = record
    { map = B.Tables.observer (diagrams i0) Large (first .fst) ∘ move i0
    ; node = λ v → B.Tables.View.node (first .fst .snd) (F.vertices c v)
    ; edge = B.Tables.View.edge (first .fst .snd) }
  first-full : After.Full
  first-full = first-table , first-view
  first-ok : (v : R.Vertices Small)
    → Cone.Coordinates.Allowed pole (color (F.vertices first-table v))
  first-ok v = first .snd (F.vertices c v)

  strict-restriction : (x : R.Realization Small)
    → radial (diagrams i0) first (move i0 x) ≡ AfterColor.radius first-full pole first-ok x
  strict-restriction (G.vertex v) = refl
  strict-restriction (G.edge e i) = refl

  table-path : first-table ≡ Chain.table (b .fst) c
  table-path = F.morphism-path set-large first-table (Chain.table (b .fst) c)
    (λ v i → F.vertices (moving i .fst .fst) (F.vertices c v))
    (λ e i → F.edges (moving i .fst .fst) e)
  full-path : first-full ≡ Chain.full b c
  full-path = After.route first-full (Chain.full b c) table-path

  move-observer : (x : R.Realization Small)
    → After.observer first-full x ≡ Before.observer b (forget (move i1 x))
  move-observer x i = B.Tables.observer (diagrams i) Large (moving i .fst) (move i x)
  before-observer : (x : R.Realization Small)
    → After.observer first-full x ≡ Before.observer b (F.realize c x)
  before-observer x = move-observer x ∙ cong (Before.observer b) (forget-move x)
  after-observer : (x : R.Realization Small)
    → After.observer first-full x ≡ After.observer (Chain.full b c) x
  after-observer x = cong (λ a → After.observer a x) full-path

  move-radius : (x : R.Realization Small)
    → cong graph (move-observer x) ∙ radial (diagrams i1) last (move i1 x)
      ≡ radial (diagrams i0) first (move i0 x)
  move-radius x = Square→compPath (λ i j → radial (diagrams i) (moving i) (move i x) j)
    ∙ sym (rUnit (radial (diagrams i0) first (move i0 x)))

  forget-radius : (x : R.Realization Small)
    → cong graph (cong (Before.observer b) (forget-move x))
      ∙ BeforeColor.radius b pole ok (F.realize c x)
      ≡ radial (diagrams i1) last (move i1 x)
  forget-radius x = Square→compPath
      (λ i j → BeforeColor.radius b pole ok (forget-move x i) j)
    ∙ sym (rUnit (BeforeColor.radius b pole ok (forget (move i1 x))))
    ∙ edge-restriction (move i1 x)

  before-radius : (x : R.Realization Small)
    → cong graph (before-observer x) ∙ BeforeColor.radius b pole ok (F.realize c x)
      ≡ AfterColor.radius first-full pole first-ok x
  before-radius x = cong (_∙ BeforeColor.radius b pole ok (F.realize c x))
      (cong-∙ graph (move-observer x) (cong (Before.observer b) (forget-move x)))
    ∙ sym (assoc (cong graph (move-observer x))
      (cong graph (cong (Before.observer b) (forget-move x)))
      (BeforeColor.radius b pole ok (F.realize c x)))
    ∙ cong (cong graph (move-observer x) ∙_) (forget-radius x)
    ∙ move-radius x ∙ strict-restriction x

  after-radius : (x : R.Realization Small)
    → cong graph (after-observer x)
        ∙ AfterColor.radius (Chain.full b c) pole (λ v → ok (F.vertices c v)) x
      ≡ AfterColor.radius first-full pole first-ok x
  after-radius x = AfterColor.transports first-full (Chain.full b c) full-path
    pole pole refl first-ok (λ v → ok (F.vertices c v)) x
    ∙ sym (rUnit (AfterColor.radius first-full pole first-ok x))

  observer-homotopy : (x : R.Realization Small)
    → Before.observer b (F.realize c x) ≡ After.observer (Chain.full b c) x
  observer-homotopy x = sym (before-observer x) ∙ after-observer x

  corrected-restriction : (x : R.Realization Small)
    → cong graph (observer-homotopy x)
        ∙ AfterColor.radius (Chain.full b c) pole (λ v → ok (F.vertices c v)) x
      ≡ BeforeColor.radius b pole ok (F.realize c x)
  corrected-restriction x = cong
      (_∙ AfterColor.radius (Chain.full b c) pole (λ v → ok (F.vertices c v)) x)
      (cong-∙ graph (sym (before-observer x)) (after-observer x))
    ∙ compare-radii (cong graph (before-observer x)) (cong graph (after-observer x))
      (AfterColor.radius first-full pole first-ok x)
      (BeforeColor.radius b pole ok (F.realize c x))
      (AfterColor.radius (Chain.full b c) pole (λ v → ok (F.vertices c v)) x)
      (before-radius x) (after-radius x)

  observer-vertex : (v : R.Vertices Small) → observer-homotopy (G.vertex v) ≡ refl
  observer-vertex v = cong (λ p → sym p ∙ after-observer (G.vertex v)) before-node
    ∙ lCancel (after-observer (G.vertex v))
    where
    last-node : Before.observer b (G.vertex (F.vertices c v))
      ≡ G.vertex (F.vertices (b .fst) (F.vertices c v))
    last-node = Before.View.node (b .snd) (F.vertices c v)
    node-path : F.vertices first-table v ≡ F.vertices (b .fst) (F.vertices c v)
    node-path i = F.vertices (moving i .fst .fst) (F.vertices c v)
    moving-square :
      move-observer (G.vertex v) ∙ last-node
      ≡ B.Tables.View.node (first .fst .snd) (F.vertices c v) ∙ cong G.vertex node-path
    moving-square = Square→compPath
      (λ i j → B.Tables.View.node (moving i .fst .snd) (F.vertices c v) j)
    after-square :
      after-observer (G.vertex v) ∙ last-node
      ≡ B.Tables.View.node (first .fst .snd) (F.vertices c v) ∙ cong G.vertex node-path
    after-square = Square→compPath (λ i j → After.View.node (full-path i .snd) v j)
    before-node : before-observer (G.vertex v) ≡ after-observer (G.vertex v)
    before-node = sym (rUnit (move-observer (G.vertex v)))
      ∙ cancel-right (move-observer (G.vertex v)) (after-observer (G.vertex v))
        last-node (moving-square ∙ sym after-square)

  observer-trivial : isGroupoid (R.Realization Large) → (x : R.Realization Small)
    → observer-homotopy x ≡ refl
  observer-trivial one (G.vertex v) = observer-vertex v
  observer-trivial one (G.edge e i) = isProp→PathP
    (λ i → one _ _ (observer-homotopy (G.edge e i)) refl)
    (observer-vertex (R.source Small e)) (observer-vertex (R.target Small e)) i

  restriction : isGroupoid (R.Realization Large) → (x : R.Realization Small)
    → BeforeColor.radius b pole ok (F.realize c x)
      ≡ AfterColor.radius (Chain.full b c) pole (λ v → ok (F.vertices c v)) x
  restriction one x = sym (corrected-restriction x)
    ∙ cong (_∙ AfterColor.radius (Chain.full b c) pole (λ v → ok (F.vertices c v)) x)
      (cong (cong graph) (observer-trivial one x))
    ∙ sym (lUnit (AfterColor.radius (Chain.full b c) pole (λ v → ok (F.vertices c v)) x))
