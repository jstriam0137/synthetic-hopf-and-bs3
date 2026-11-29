{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ChamberEdgeTables where

-- A chamber table retains the vertex/edge labels, endpoint paths and
-- complete graph observer. Paths of tables therefore transport the
-- whole radial construction, including every edge square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (isPropUnit*)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.GraphObservers as O
import SyntheticGeometry.BS3.Physical.ObserverImages as Images
import SyntheticGeometry.BS3.Physical.ThreeRayMorphisms as M
import SyntheticGeometry.BS3.Physical.ThreeRayCones as C
import SyntheticGeometry.BS3.Physical.ThreeRayGraph as Draw
import SyntheticGeometry.BS3.Physical.OuterCone as Outer
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Tables {ℓ : Level} (Source Target : R.Diagram ℓ) where
  Table = F.Morphism Source Target
  points : Table → R.Vertices Source → R.Realization Target
  points b v = G.vertex (F.vertices b v)
  winding : (b : Table) (e : R.Edges Source)
    → points b (R.source Source e) ≡ points b (R.target Source e)
  winding b e = cong (F.realize b) (G.edge e)
  module View (b : Table) = O.Maps (R.source Source) (R.target Source) (points b) (winding b)
    using (Observer; map; node; edge; observers-contractible)
  View : Table → Type ℓ
  View b = View.Observer b
  Full : Type ℓ
  Full = Σ Table View
  observer : Full → R.Realization Source → R.Realization Target
  observer (b , v) = View.map v

  canonical : (b : Table) → View b
  canonical b = record
    { map = F.realize b
    ; node = λ v → refl
    ; edge = λ e → sym (rUnit (winding b e)) ∙ lUnit (winding b e)
    }

  route : (a b : Full) → a .fst ≡ b .fst → a ≡ b
  route a b p = ΣPathP (p , isProp→PathP
    (λ i → isContr→isProp (View.observers-contractible (p i))) (a .snd) (b .snd))

  module Colored {N A D : Type ℓ} (setA : isSet A) (setD : isSet D)
    (color : R.Vertices Target → Labels N A D)
    (adj : (e : R.Edges Target)
      → Adjacent (color (R.source Target e)) (color (R.target Target e))) where
    module Codes (b : Table) = M.Morphism Source Target b color adj
      using (graph; colors; near; winding; step)
    graph : R.Realization Target → Space N A D
    graph = Draw.Draw.graph (R.source Target) (R.target Target) color adj
    module Image (b : Table) = Images.Image (R.source Source) (R.target Source)
      (points b) (winding b) graph
      (λ v → Outer.Coordinates.ray (C.Coordinates.tag (Codes.colors b v)))
      (λ e → Outer.Coordinates.segment
        (C.Coordinates.tag (Codes.colors b (R.source Source e)))
        (C.Coordinates.tag (Codes.colors b (R.target Source e)))
        (C.Coordinates.wire _ _ (Codes.near b e)))
      (λ v → C.Coordinates.node (Codes.colors b v)) (Codes.step b)
      using (image; module Target)

    module Cone (a : Full) = C.Graph setA setD (R.source Source) (R.target Source)
      (Codes.colors (a .fst)) (Codes.near (a .fst))
      (graph ∘ observer a)
      (Image.Target.node (Image.image (a .fst) (a .snd)))
      (Image.Target.edge (Image.image (a .fst) (a .snd))) using (radial; shared)
    Allowed = C.Coordinates.Allowed {N = N} {A = A} {D = D}
    permit-prop : (p : A ⊎ D) (v : Labels N A D) → isProp (Allowed p v)
    permit-prop (inl a) (inl n) = isPropUnit*
    permit-prop (inr d) (inl n) = isPropUnit*
    permit-prop (inl a) (inr (inl b)) = setA b a
    permit-prop (inr d) (inr (inr e)) = setD e d
    permit-prop (inl a) (inr (inr d)) = isPropUnit*
    permit-prop (inr d) (inr (inl a)) = isPropUnit*

    center : A ⊎ D → Space N A D
    center p = J.inr (C.Coordinates.angle {N = N} p)

    radius : (a : Full) (p : A ⊎ D)
      → ((v : R.Vertices Source) → Allowed p (color (F.vertices (a .fst) v)))
      → (x : R.Realization Source) → graph (observer a x) ≡ center p
    radius a p ok = Cone.radial a p ok

    transports : (a b : Full) (h : a ≡ b) (p q : A ⊎ D) (s : p ≡ q)
      (left : (v : R.Vertices Source) → Allowed p (color (F.vertices (a .fst) v)))
      (right : (v : R.Vertices Source) → Allowed q (color (F.vertices (b .fst) v)))
      (x : R.Realization Source)
      → cong graph (cong (λ z → observer z x) h) ∙ radius b q right x
        ≡ radius a p left x ∙ cong center s
    transports a b h p q s left right x = Square→compPath
      (λ i j → radius (h i) (s i) (permitted i) x j)
      where
      permitted : PathP (λ i → (v : R.Vertices Source)
        → Allowed (s i) (color (F.vertices (h i .fst) v))) left right
      permitted = isProp→PathP (λ i → isPropΠ λ v → permit-prop (s i)
        (color (F.vertices (h i .fst) v))) left right
