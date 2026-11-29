{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.SemicircleChartLaw where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.HITs.Susp
open import Cubical.Homotopy.Connected
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.CircleTruncation
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
import SyntheticGeometry.BS3.Polar.Assembly as Assembly
import SyntheticGeometry.BS3.Polar.Semicircles as Semi
import SyntheticGeometry.BS3.Polar.AngularMarkedMaps as Angular
import SyntheticGeometry.BS3.Polar.EndpointMarks as E
import SyntheticGeometry.BS3.Polar.TwoMarkedCharts as Two
import SyntheticGeometry.BS3.Polar.MarkedCocycle as Cocycle

module Chart (T : TwoPointSets) (C : Type₀) (circle : CircleModel C)
  (a : C → C) (angle : (y : C) → C ≃ Susp (T .fst))
  (at-north : (y : C) → angle y .fst y ≡ north)
  (at-south : (y : C) → angle y .fst (a y) ≡ south)
  {X : Type₀} (r : X → X) (cap : X ≃ J.join (T .fst) C)
  (comm : (x : X) → cap .fst (r x) ≡ J.join→ (polar-swap T .fst) a (cap .fst x))
  (src : Bool → X) (move : r (src true) ≡ src false)
  (connected : isConnected 3 X) (v : C)
  (positive : cap .fst (src true) ≡ J.inr v)
  (negative : cap .fst (src false) ≡ J.inr (a v))
  (square : cong (cap .fst) move ∙ negative
    ≡ comm (src true) ∙ cong (J.join→ (polar-swap T .fst) a) positive) where

  module S = Semi.Signed T C circle a angle at-north at-south
  module M = Angular.Circle T C v (a v)
  module MS = M.Sphere cap src positive negative
  module K = Two.Polar E.base r src move connected E.endpoint E.link

  marked : MS.M.Maps
  marked = MS.on-sphere (M.raw S.polar-semicircle-chart (S.polar-semicircle-antipode v))

  action : K.Action marked
  action x = cong (S.polar-semicircle-sphere .fst) (comm x)
    ∙ S.polar-semicircle-sphere-antipode (cap .fst x)

  anchored : K.Law marked action
  anchored = Cocycle.Composition.padded-diagram
    (S.polar-semicircle-sphere .fst) (J.join→ (polar-swap T .fst) a)
    (polar-antipode S.polar-semicircle-class) S.polar-semicircle-sphere-antipode
    (cong (cap .fst) move) (comm (src true)) positive negative square

  actual : PolarChart X r
  actual = S.polar-semicircle-class , compEquiv cap S.polar-semicircle-sphere , action

  presents-chart : K.chart marked action ≡ actual
  presents-chart i = S.polar-semicircle-class ,
    ((actual .snd .fst .fst) , isPropIsEquiv (actual .snd .fst .fst)
      (K.chart marked action .snd .fst .snd) (actual .snd .fst .snd) i) , action

  presents : (z : Frames.Intrinsic.Frames r)
    → Assembly.chart-to-plane (K.chart marked action) z ≡ Assembly.chart-to-plane actual z
  presents z = refl
