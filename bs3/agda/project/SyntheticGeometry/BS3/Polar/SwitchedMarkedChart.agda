{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.SwitchedMarkedChart where

-- Switching the two polar vertices preserves the complete anchored
-- antipodal equation.  The equatorial marks and their linking path are
-- fixed by the switch, without discarding any cocycle data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.EndpointMarks as Ends
import SyntheticGeometry.BS3.Polar.OrientedChart as Oriented
import SyntheticGeometry.BS3.Polar.TwoMarkedCharts as Two
import SyntheticGeometry.BS3.Polar.MarkedCocycle as Cocycle
import SyntheticGeometry.BS3.Polar.Assembly as Assembly

module Geometry {X : Type₀} (src : Bool → X) where
  Maps = Two.Marked.Maps (λ i → polar-sphere (Ends.base i)) src Ends.endpoint

  marks : (i : Ends.Index) (e : X ≃ polar-sphere (Ends.base i))
    (n : (b : Bool) → e .fst (src b) ≡ Ends.endpoint i b)
    → (b : Bool) → Oriented.switch-poles (Ends.base i) .fst (e .fst (src b))
      ≡ Ends.endpoint i b
  marks i@(T , k , n , s , p) e m true =
    cong (Oriented.switch-poles (Ends.base i) .fst) (m true)
  marks i@(T , k , n , s , p) e m false =
    cong (Oriented.switch-poles (Ends.base i) .fst) (m false)

  switched : Maps → Maps
  switched (i , e , n) = i ,
    compEquiv e (Oriented.switch-poles (Ends.base i)) , marks i e n


module Construction {X : Type₀} (a : X → X)
  (src : Bool → X) (move : a (src true) ≡ src false)
  (connected : isConnected 3 X) where

  module M = Two.Polar Ends.base a src move connected Ends.endpoint Ends.link
    using (Action; Law; chart)
  module G = Geometry src
  open G public using (Maps; marks; switched)

  action : (r : Maps) → M.Action r → M.Action (switched r)
  action r c x = cong (Oriented.switch-poles (Ends.base (r .fst)) .fst) (c x)
    ∙ Oriented.switch-commutes (Ends.base (r .fst)) (r .snd .fst .fst x)

  law : (r : Maps) (c : M.Action r) → M.Law r c
    → M.Law (switched r) (action r c)
  law r@(i@(T , k , n , s , p) , e , m) c h =
    sym (congFunct sw (cong (e .fst) move) (m false))
    ∙ cong (cong sw) h
    ∙ congFunct sw (c (src true)) (cong anti (m true) ∙ Ends.link i)
    ∙ cong (cong sw (c (src true)) ∙_)
      (congFunct sw (cong anti (m true)) (Ends.link i))
    ∙ cong (λ q → cong sw (c (src true)) ∙ (q ∙ Ends.link i)) at-mark
    ∙ cong (cong sw (c (src true)) ∙_)
      (sym (assoc (comm (e .fst (src true)))
        (cong anti (cong sw (m true))) (Ends.link i)))
    ∙ assoc (cong sw (c (src true))) (comm (e .fst (src true)))
      (cong anti (cong sw (m true)) ∙ Ends.link i)
    where
    sw = Oriented.switch-poles (Ends.base i) .fst
    anti = polar-antipode (Ends.base i)
    comm = Oriented.switch-commutes (Ends.base i)
    at-mark : cong sw (cong anti (m true))
      ≡ comm (e .fst (src true)) ∙ cong anti (cong sw (m true))
    at-mark = Cocycle.Composition.along sw anti anti comm (m true)
      ∙ sym (rUnit (comm (e .fst (src true)) ∙ cong anti (cong sw (m true))))

  chart-readback : (r : Maps) (c : M.Action r)
    → M.chart (switched r) (action r c) ≡ Oriented.switch (M.chart r c)
  chart-readback r c = refl

  plane-readback : (r : Maps) (c : M.Action r)
    (z : Frames.Intrinsic.Frames a)
    → Assembly.chart-to-plane (M.chart (switched r) (action r c)) z
      ≡ Assembly.chart-to-plane (Oriented.switch (M.chart r c)) z
  plane-readback r c z = refl
