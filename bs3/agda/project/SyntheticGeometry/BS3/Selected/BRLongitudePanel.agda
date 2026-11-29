{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.BRLongitudePanel where

-- The complete original BR square movie on either closed semicircle,
-- compared with the longitude disk chart relative to both chosen caps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.JoinDiamond as BR
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as PD
import SyntheticGeometry.BS3.Selected.HopfProjection as Hopf
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.BRDiamondNaturality as N
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere

private variable ℓ : Level

Edges : (Y : Type ℓ) → Type ℓ
Edges Y = Σ (Interval → Y) (λ l → Σ (Interval → Y) (λ r → (i j : Interval) → l i ≡ r j))

module Layout {Y : Type ℓ} (e : Edges Y) where
  edge = e .snd .snd
  Family : Interval → Type ℓ
  Family i = R.Oriented (edge S.south S.north) (edge i i) (edge S.south i) (edge i S.north)
  north-cap = R.vertical (edge S.south S.north) (edge S.north S.north)
  south-cap = R.horizontal (edge S.south S.north) (edge S.south S.south)
  module Sections = R.Sections Family S.north S.south north-cap south-cap
  Panels = Sections.Data

read : {Y : Type ℓ} → (Jn.join Interval Interval → Y) → Edges Y
read f = (λ i → f (Jn.inl i)) , (λ j → f (Jn.inr j)) , (λ i j → cong f (Jn.push i j))

realize : {Y : Type ℓ} → Edges Y → Jn.join Interval Interval → Y
realize e (Jn.inl i) = e .fst i
realize e (Jn.inr j) = e .snd .fst j
realize e (Jn.push i j t) = e .snd .snd i j t

interval-square : (i : Interval) → N.SquareAt Interval S.south i S.north i
interval-square i = BR.Shape.square Interval Interval S.south i S.north i
  (BR.Suspension.diamond Unit i)

native : {Y : Type ℓ} (f : Jn.join Interval Interval → Y) → Layout.Panels (read f)
native f .fst i = R.map-square f (interval-square i)
native f .snd .fst = R.Mapping.vertical-cap f (Jn.push S.south S.north) (Jn.push S.north S.north)
native f .snd .snd = R.Mapping.horizontal-cap f (Jn.push S.south S.north) (Jn.push S.south S.south)

standard : {Y : Type ℓ} (e : Edges Y) → Layout.Panels e
standard e = native (realize e)

draw : Jn.join C C → S.Susp C
draw = PD.draw angle

draw-original : (z : Jn.join C C)
  → Hopf.Complex.picture (Jn.join→ negative (λ x → x) z) ≡ draw z
draw-original (Jn.inl x) = refl
draw-original (Jn.inr y) = refl
draw-original (Jn.push x y i) = refl
raw-square : (s : C) → R.Labels.SquareAt S.merid
  (angle S.south S.north) (angle s s) (angle S.south s) (angle s S.north)
raw-square s = R.map-square draw
  (BR.Shape.square C C S.south s S.north s (BR.Suspension.diamond Real s))

raw-north : raw-square S.north
  ≡ R.vertical (S.merid (angle S.south S.north)) (S.merid (angle S.north S.north))
raw-north = R.Mapping.vertical-cap draw (Jn.push S.south S.north) (Jn.push S.north S.north)
raw-south : raw-square S.south
  ≡ R.horizontal (S.merid (angle S.south S.north)) (S.merid (angle S.south S.south))
raw-south = R.Mapping.horizontal-cap draw (Jn.push S.south S.north) (Jn.push S.south S.south)

MarkedSquare : C → Type₀
MarkedSquare s = R.Labels.SquareAt S.merid S.north S.south s (S.invSusp s)
marked : (s : C) → MarkedSquare s
marked s = R.Labels.change S.merid (upper S.north) (diagonal-mark s)
  (upper s) (lower-mark s) (raw-square s)

marked-north : marked S.north ≡ R.vertical (S.merid S.north) (S.merid S.south)
marked-north = R.Labels.mark-vertical S.merid raw-north
  (upper S.north) (diagonal-mark S.north) (lower-mark S.north) diagonal-north
marked-south : marked S.south ≡ R.horizontal (S.merid S.north) (S.merid S.south)
marked-south = R.Labels.mark-horizontal S.merid raw-south
  (upper S.north) (diagonal-mark S.south) (upper S.south) (lower-mark S.south)
  diagonal-south lower-south

module Closed (k : Real) where
  module H = ClosedHalf k
  ch = chamber k
  MarkedPanels = R.Sections.Data (λ i → MarkedSquare (ch i)) S.north S.south
    (R.vertical (S.merid S.north) (S.merid S.south))
    (R.horizontal (S.merid S.north) (S.merid S.south))

  layout : H.MarkedChart → Edges (S.Susp C)
  layout frame = (λ _ → S.north) , (λ _ → S.south) ,
    (λ i j → S.merid (frame .fst .fst (i , j)))

  normalize : (frame : H.MarkedChart) → Layout.Panels (layout frame) → MarkedPanels
  normalize frame incoming .fst i = R.Labels.change S.merid
    (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side i)
    (frame .fst .snd upper-side i) (frame .fst .snd lower-side i) (incoming .fst i)
  normalize frame incoming .snd .fst = R.Labels.mark-vertical S.merid (incoming .snd .fst)
    (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side S.north)
    (frame .fst .snd lower-side S.north) (frame .snd .snd .fst)
  normalize frame incoming .snd .snd = R.Labels.mark-horizontal S.merid (incoming .snd .snd)
    (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side S.south)
    (frame .fst .snd upper-side S.south) (frame .fst .snd lower-side S.south)
    (frame .snd .snd .snd) (frame .snd .fst)

  panel : H.MarkedChart → MarkedPanels
  panel frame = normalize frame (standard (layout frame))

  relative-panel : panel H.genuine-chart ≡ panel H.hemisphere-chart
  relative-panel = cong panel H.relative-chart

  private
    inc : Jn.join Interval Interval → Jn.join C C
    inc = Jn.join→ ch ch
    module Naturality = N.Suspension (λ (_ : Unit) → k)
    E = layout H.genuine-chart

    raw-actual : Layout.Panels E
    raw-actual .fst i = raw-square (ch i)
    raw-actual .snd .fst = raw-north
    raw-actual .snd .snd = raw-south

    raw-included : Layout.Panels E
    raw-included .fst i = R.map-square draw (R.map-square inc (interval-square i))
    raw-included .snd .fst = cong (R.map-square draw) (Naturality.natural S.north) ∙ raw-north
    raw-included .snd .snd = cong (R.map-square draw) (Naturality.natural S.south) ∙ raw-south

    included : raw-included ≡ raw-actual
    included = Layout.Sections.fixed-path E raw-included raw-actual
      (λ i → cong (R.map-square draw) (Naturality.natural i)) refl refl

    composed : raw-included ≡ native (draw ∘ inc)
    composed h .fst i = R.map-square draw (R.map-square inc (interval-square i))
    composed h .snd .fst = R.Composition.vertical-compose inc draw
      (Jn.push S.south S.north) (Jn.push S.north S.north) h
    composed h .snd .snd = R.Composition.horizontal-compose inc draw
      (Jn.push S.south S.north) (Jn.push S.south S.south) h

    whole : (z : Jn.join Interval Interval) → draw (inc z) ≡ realize E z
    whole (Jn.inl i) = refl
    whole (Jn.inr j) = refl
    whole (Jn.push i j t) = refl

    to-standard : native (draw ∘ inc) ≡ standard E
    to-standard h = native (λ z → whole z h)

    raw-restriction : raw-actual ≡ standard E
    raw-restriction = sym included ∙ composed ∙ to-standard

  actual-panel : MarkedPanels
  actual-panel = normalize H.genuine-chart raw-actual

  actual-panel-readback : (i : Interval) → actual-panel .fst i ≡ marked (ch i)
  actual-panel-readback i = refl

  actual-panel-disk : actual-panel ≡ panel H.hemisphere-chart
  actual-panel-disk = cong (normalize H.genuine-chart) raw-restriction ∙ relative-panel

  native-view : ((λ i → marked (ch i)) , (marked-north , marked-south)) ≡ actual-panel
  native-view = refl

  marked-disk-restriction : ((λ i → marked (ch i)) , (marked-north , marked-south))
    ≡ panel H.hemisphere-chart
  marked-disk-restriction = native-view ∙ actual-panel-disk
