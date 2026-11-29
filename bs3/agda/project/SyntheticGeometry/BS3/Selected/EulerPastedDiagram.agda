{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.EulerPastedDiagram where

-- A global longitude diagram for the actual normalized Euler action.
-- Its column marks are assembled from the retained exterior caps and
-- central pole readings; all mixed squares use those same markings.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.EulerEdgeCylinder as Cylinder
import SyntheticGeometry.BS3.Selected.EulerExteriorObservation as Reading
import SyntheticGeometry.BS3.Selected.EulerExteriorStrips as Strips
import SyntheticGeometry.BS3.Selected.NormalizerWeightedEuler as W
import SyntheticGeometry.BS3.Selected.ExteriorCancellation as K
import SyntheticGeometry.BS3.Selected.DirectExteriorMarks as Direct
import SyntheticGeometry.BS3.Selected.Join2 as J2
import SyntheticGeometry.BS3.Selected.LongitudeDiagram as Longitude
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as Diamond

module L = Longitude.Shape C
open J2.Data
open Diamond using (AC; BD; BC; AD)

raw-action : J.join C C → J.join C C → S.Susp C
raw-action a x = Cylinder.normalized a (Input.input x)
raw : J2.Data C C C C (S.Susp C)
raw = J2.diagram raw-action

q : C → C → Input.Q
q c d = Input.longitude (Input.ratio c d)

labels : L.Labels
labels (AC , a , b , c) = W.weight (multiply a (conjugate b)) S.north
labels (BD , a , b , d) = W.weight (multiply a (conjugate b)) S.south
labels (BC , a , c , d) = Input.read (Reading.R.A.rotate (multiply a a) (q c d))
labels (AD , b , c , d) = Input.read
  (Reading.R.A.rotate (multiply (conjugate b) (conjugate b))
    (J.join→ not (λ v → v) (q c d)))

top : (a b : C) → lower-edge raw C-point a b ≡ S.merid (W.weight (multiply a (conjugate b)) S.north)
top a b = (P.display (J.inl true)
  ∙ cong₂ _∙_ F.before-north (cong₂ _∙_ F.central-north F.after-north))
  ∙ K.trim (S.merid (W.weight P.p S.north))
  where
  module P = Cylinder.Pieces a (conjugate b)
  module F = Strips.Pieces a (conjugate b)

bottom : (a b : C) → upper-edge raw C-point a b ≡ sym (S.merid (W.weight (multiply a (conjugate b)) S.south))
bottom a b = (P.display (J.inl false)
  ∙ cong₂ _∙_ F.before-south (cong₂ _∙_ F.central-south F.after-south))
  ∙ K.trim (sym (S.merid (W.weight P.p S.south)))
  where
  module P = Cylinder.Pieces a (conjugate b)
  module F = Strips.Pieces a (conjugate b)

left : (a c d : C) → left-edge raw a c d ≡ S.merid (labels (BC , a , c , d))
left a c d = Reading.ReadExterior.first-edge a C-point (q c d)
right : (b c d : C) → right-edge raw b c d ≡ sym (S.merid (labels (AD , b , c , d)))
right b c d = Reading.ReadExterior.last-edge C-point (conjugate b) (q c d)

filled : L.Filled labels
filled a b c d = K.change (top a b) (bottom a b) (left a c d) (right b c d)
  (interchange raw a b c d)
diagram : L.Diagram
diagram = labels , filled

variation : I → J2.Data C C C C (S.Susp C)
variation t .ll a c = S.north
variation t .lr a d = S.south
variation t .rl b c = S.south
variation t .rr b d = S.north
variation t .left-edge a c d = left a c d t
variation t .right-edge b c d = right b c d t
variation t .lower-edge c a b = top a b t
variation t .upper-edge d a b = bottom a b t
variation t .interchange a b c d = K.change-filler
  (top a b) (bottom a b) (left a c d) (right b c d) (interchange raw a b c d) t

identification : raw ≡ L.data-of diagram
identification t = variation t
computes : (a x : J.join C C) → J2.evaluate (L.data-of diagram) a x ≡ Input.action a x
computes a x = cong (λ r → J2.evaluate r a x) (sym identification)
  ∙ J2.evaluates raw-action a x ∙ sym (Cylinder.actual-action a x)

module At (a b c d : C) where
  module P = Cylinder.Pieces a (conjugate b)
    using (p; before; central; after; display; central-pasting)
  module R = Reading.ReadExterior a (conjugate b)
    using (before-angle; after-angle; first-edge; enter-edge; exit-edge; last-edge)
  module E = Strips.Pieces a (conjugate b)
    using (before-north; before-south; after-north; after-south; central-north; central-south;
      before-square; after-square)
  ray = q c d
  t = W.weight P.p S.north
  btm = W.weight P.p S.south
  l = R.before-angle i0 ray
  l′ = R.before-angle i1 ray
  r = R.after-angle i0 ray
  r′ = R.after-angle i1 ray
  u : l ≡ l′
  u i = R.before-angle i ray
  v : r ≡ r′
  v i = R.after-angle i ray

  pre = Cylinder.cylinder P.before (Input.arc ray)
  middle = Cylinder.cylinder P.central (Input.arc ray)
  post = Cylinder.cylinder P.after (Input.arc ray)
  module Finish = Direct.Compare t btm l l′ r r′ u v
    (P.display (J.inl true)) (P.display (J.inl false))
    E.before-north E.before-south E.central-north E.central-south E.after-north E.after-south
    (R.first-edge ray) (R.enter-edge ray) (R.exit-edge ray) (R.last-edge ray)
    pre middle post (E.before-square ray) (E.after-square ray)

  pasting : K.change (P.display (J.inl true)) (P.display (J.inl false)) refl refl
      (interchange raw a b c d) ≡ K.paste pre (K.paste middle post)
  pasting = fromPathP (P.central-pasting (Input.arc ray))

  center-frame : Diamond.Framed C
  center-frame = ((t , btm) , (l′ , r)) ,
    K.change E.central-north E.central-south (R.enter-edge ray) (R.exit-edge ray) middle

  frame-to-center : L.frame diagram a b c d ≡ center-frame
  frame-to-center = Finish.finish (interchange raw a b c d) pasting center-frame refl
