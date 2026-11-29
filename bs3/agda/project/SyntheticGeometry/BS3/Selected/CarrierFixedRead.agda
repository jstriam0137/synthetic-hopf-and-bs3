{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierFixedRead where

-- The full carrier comparison in a data type whose four outer vertices
-- and two pole paths are fixed.  Only the two moving inner vertices and
-- their incident paths vary.  This prevents a comparison in an ambient
-- square-data record from silently forgetting the chosen pole framing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.CarrierColumns as C
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges
import SyntheticGeometry.BS3.Selected.ColumnNormalization as Normalization

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module P = Sweep.Motion Bool not (input .fst) B
    using (Sphere; plane; shape; index; shared; columns; relative;
      full-restriction; module Glue; module Hemisphere)
  module D = C.Draw Bool not (input .fst) using (K; shape; drawing)
  module H = P.Hemisphere k
    using (middle; coordinates; before; last; disk; disk-equator; mirror-index;
      module Inclusion)
  module E = H.Inclusion using (chart; comparison)

  record Shape : Type₀ where
    field
      y z : P.Sphere
      incoming : (a : Bool) → J.inl (not a) ≡ y
      outgoing : (a : Bool) → J.inl a ≡ z

  ordinary : Shape → O.Shape Bool P.Sphere
  ordinary d .O.Shape.x₀ a = J.inl (not a)
  ordinary d .O.Shape.x₁ a = J.inl a
  ordinary d .O.Shape.y = Shape.y d
  ordinary d .O.Shape.z = Shape.z d
  ordinary d .O.Shape.left a = cong P.plane (input .fst (J.inl a))
  ordinary d .O.Shape.incoming = Shape.incoming d
  ordinary d .O.Shape.outgoing = Shape.outgoing d

  Data : Type₀
  Data = Σ Shape (λ d → O.Column (ordinary d))

  source-shape : D.K → Shape
  source-shape q .Shape.y = E.chart (O.Shape.y (D.shape q))
  source-shape q .Shape.z = E.chart (O.Shape.z (D.shape q))
  source-shape q .Shape.incoming a = cong E.chart (O.Shape.incoming (D.shape q) a)
  source-shape q .Shape.outgoing a = cong E.chart (O.Shape.outgoing (D.shape q) a)

  middle-shape : D.K → Shape
  middle-shape q .Shape.y = O.Shape.y (H.middle q)
  middle-shape q .Shape.z = O.Shape.z (H.middle q)
  middle-shape q .Shape.incoming = O.Shape.incoming (H.middle q)
  middle-shape q .Shape.outgoing = O.Shape.outgoing (H.middle q)

  final-shape : D.K → Shape
  final-shape q .Shape.y = O.Shape.y (P.shape (P.index k q))
  final-shape q .Shape.z = O.Shape.z (P.shape (P.index k q))
  final-shape q .Shape.incoming = O.Shape.incoming (P.shape (P.index k q))
  final-shape q .Shape.outgoing = O.Shape.outgoing (P.shape (P.index k q))

  coordinates : (q : D.K) → source-shape q ≡ middle-shape q
  coordinates q t .Shape.y = O.Shape.y (H.coordinates q t)
  coordinates q t .Shape.z = O.Shape.z (H.coordinates q t)
  coordinates q t .Shape.incoming = O.Shape.incoming (H.coordinates q t)
  coordinates q t .Shape.outgoing = O.Shape.outgoing (H.coordinates q t)

  last : (q : D.K) → middle-shape q ≡ final-shape q
  last q t .Shape.y = O.Shape.y (H.last q t)
  last q t .Shape.z = O.Shape.z (H.last q t)
  last q t .Shape.incoming = O.Shape.incoming (H.last q t)
  last q t .Shape.outgoing = O.Shape.outgoing (H.last q t)

  reference : Bool → Data
  reference b = final-shape (J.inl b) , P.shared b
  Relative : Type₀
  Relative = Σ (D.K → Data) (λ f → (b : Bool) → f (J.inl b) ≡ reference b)

  source-column : (q : D.K) → O.Column (ordinary (source-shape q))
  source-column q = O.map-column E.chart (D.drawing q)
  source : Relative
  source .fst q = source-shape q , source-column q
  source .snd b = refl

  middle : Relative
  middle .fst q = middle-shape q , H.before q
  middle .snd b t = final-shape (J.inl b) , transportRefl (source-column (J.inl b)) t

  source-middle : source ≡ middle
  source-middle t .fst q = coordinates q t ,
    subst-filler (λ d → O.Column (ordinary d)) (coordinates q) (source-column q) t
  source-middle t .snd b j = final-shape (J.inl b) ,
    transportRefl (source-column (J.inl b)) (~ t ∨ j)

  pack : P.Glue.Panel k → Relative
  pack d .fst q = final-shape q , d .fst q
  pack d .snd b t = final-shape (J.inl b) , d .snd b t
  disk : Relative
  disk = pack (H.disk , H.disk-equator)
  middle-disk : middle ≡ disk
  middle-disk t .fst q = last q t ,
    subst-filler (λ d → O.Column (ordinary d)) (last q) (H.before q) t
  middle-disk t .snd b j = final-shape (J.inl b) ,
    compPath-filler' (transportRefl (H.before (J.inl b)))
      (transportRefl (source-column (J.inl b))) t j

  global : Relative
  global = pack (P.Glue.restrict P.relative k)
  full-reading : source ≡ global
  full-reading = source-middle ∙ middle-disk
    ∙ sym (cong pack (P.full-restriction k))

  RawFrame : Type₀
  RawFrame = Σ ((J.inl true ≡ J.inl {B = J.join Bool B} false)
      × (J.inl true ≡ J.inl {B = J.join Bool B} false))
    (λ r → R.Oriented (sym (cong P.plane (input .fst (J.inl true))))
      (cong P.plane (input .fst (J.inl false))) (r .fst) (r .snd))

  observe : Data → RawFrame
  observe (d , c) .fst =
    O.pair (Shape.outgoing d true) (Shape.outgoing d false) ,
    sym (O.pair (Shape.incoming d true) (Shape.incoming d false))
  observe (d , c) .snd = Longitude.read c true false

  ObservedRelative : Type₀
  ObservedRelative = Σ (D.K → RawFrame)
    (λ f → (b : Bool) → f (J.inl b) ≡ observe (reference b))
  observe-relative : Relative → ObservedRelative
  observe-relative d .fst q = observe (d .fst q)
  observe-relative d .snd b = cong observe (d .snd b)

  full-observation : observe-relative source ≡ observe-relative global
  full-observation = cong observe-relative full-reading

  mapped-frame : D.K → RawFrame
  mapped-frame q .fst =
    cong E.chart (O.pair (O.Shape.outgoing (D.shape q) true)
      (O.Shape.outgoing (D.shape q) false)) ,
    sym (cong E.chart (O.pair (O.Shape.incoming (D.shape q) true)
      (O.Shape.incoming (D.shape q) false)))
  mapped-frame q .snd = R.map-square E.chart (Longitude.read (D.drawing q) true false)

  frame-naturality : (q : D.K) → mapped-frame q ≡ observe (source .fst q)
  frame-naturality q t .fst =
    O.pair-map E.chart (O.Shape.outgoing (D.shape q) true)
      (O.Shape.outgoing (D.shape q) false) t ,
    sym (O.pair-map E.chart (O.Shape.incoming (D.shape q) true)
      (O.Shape.incoming (D.shape q) false) t)
  frame-naturality q t .snd = Longitude.read-map E.chart (D.drawing q) true false t

  mapped : ObservedRelative
  mapped .fst = mapped-frame
  mapped .snd b = frame-naturality (J.inl b)

  complete-map-naturality : mapped ≡ observe-relative source
  complete-map-naturality t .fst q = frame-naturality q t
  complete-map-naturality t .snd b j = frame-naturality (J.inl b) (t ∨ j)

  full-image : mapped ≡ observe-relative global
  full-image = complete-map-naturality ∙ full-observation

  module At (q : D.K) where
    frame : mapped-frame q ≡ observe (global .fst q)
    frame t = full-image t .fst q
    outgoing = cong (λ f → f .fst .fst) frame
    incoming = cong (λ f → f .fst .snd) frame

    -- Only the pair edges change here. The two pole paths are fixed by
    -- RawFrame itself throughout the full source-relative comparison.
    cell-image : Edges.change refl refl outgoing incoming
        (R.map-square E.chart (Longitude.read (D.drawing q) true false))
      ≡ Longitude.read (P.columns (P.index k q)) true false
    cell-image = fromPathP (λ t → frame t .snd)

    module N = Normalization.Construction input B using (north; south; reflected; direct)

    direct-image :
      Edges.change N.north N.south outgoing (incoming ∙ N.reflected (P.index k q))
        (R.map-square E.chart (Longitude.read (D.drawing q) true false))
      ≡ N.direct (P.index k q) (P.columns (P.index k q))
    direct-image = sym
        (Edges.compose-change refl refl outgoing incoming
          N.north N.south refl (N.reflected (P.index k q))
          (R.map-square E.chart (Longitude.read (D.drawing q) true false))
        ∙ (λ t → Edges.change (lUnit N.north (~ t)) (lUnit N.south (~ t))
          (rUnit outgoing (~ t)) (incoming ∙ N.reflected (P.index k q))
          (R.map-square E.chart (Longitude.read (D.drawing q) true false))))
      ∙ cong (Edges.change N.north N.south refl (N.reflected (P.index k q))) cell-image

  equator-frame : (b : Bool) → At.frame (J.inl b) ≡ frame-naturality (J.inl b)
  equator-frame b = rUnit (At.frame (J.inl b))
    ∙ Square→compPath (λ t j → full-image t .snd b j)
    ∙ sym (rUnit (frame-naturality (J.inl b)))

  equator-outgoing : (b : Bool) → At.outgoing (J.inl b)
    ≡ O.pair-map E.chart (O.Shape.outgoing (D.shape (J.inl b)) true)
      (O.Shape.outgoing (D.shape (J.inl b)) false)
  equator-outgoing b = cong (cong (λ f → f .fst .fst)) (equator-frame b)

  equator-incoming : (b : Bool) → At.incoming (J.inl b)
    ≡ cong sym (O.pair-map E.chart (O.Shape.incoming (D.shape (J.inl b)) true)
      (O.Shape.incoming (D.shape (J.inl b)) false))
  equator-incoming b = cong (cong (λ f → f .fst .snd)) (equator-frame b)


