{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierPlaneIncomingBridge where

-- The native incoming bridge is independent of its common gauge.
-- Both literal scalar tails are retained, including the reader units.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as Pole
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail as Tail
import SyntheticGeometry.BS3.Selected.SharedIncomingGaugeBridge as Shared

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B)
  (k : B) (b : Bool) where
  module P = Pole.Global input B
    using (leg-mark; incoming-mark; reflected-gauge; outgoing-gauge; module P; module N)
  module Plane = P.P using (plane)
  module N = P.N using (reflected)
  module C = Circle.Source input using (reflected-mark)
  module L = U.Longitude A B e using (read2; edge)
  module Target = Common.Common input A B e using (map; reads; leg)
  module R where
    edge : (b : Bool) → cong L.read2 (U.arc (J.inl b)) ≡ Target.leg b
    edge b = L.edge (J.inl b)
  module I where
    target = cong (cong L.read2) (N.reflected (J.inl b)) ∙ R.edge (not b)
    reader : target ≡ refl ∙ target
    reader = refl ∙ lUnit target
  marked = cong (cong Target.map) (C.reflected-mark b)
  common = Target.reads (not b)
  raw = cong (cong L.read2) (P.leg-mark (not b)) ∙ R.edge (not b)
  out-target : cong L.read2 (U.arc (J.inl (not b))) ≡ Target.leg (not b)
  out-target = refl ∙ R.edge (not b)
  out-reader : out-target ≡ refl ∙ out-target
  out-reader = refl ∙ lUnit out-target
  module Out = Tail.Diagram (cong L.read2) refl refl
    (P.leg-mark (not b)) (P.leg-mark (not b)) (R.edge (not b)) out-target
    (P.outgoing-gauge (not b)) out-reader using (tail)
  module In = Tail.Diagram (cong L.read2)
    (cong (cong Plane.plane) (C.reflected-mark b)) (N.reflected (J.inl b))
    (P.incoming-mark b) (P.leg-mark (not b)) (R.edge (not b)) I.target
    (P.reflected-gauge b) I.reader using (tail)
  module Bridge = Shared.Reading marked common using (whisker; phi; read; finish)

  bridge : Bridge.whisker (Out.tail i1) ≡ In.tail i1
  bridge = sym (cong Bridge.whisker Out.tail) ∙ Bridge.phi raw ∙ In.tail

  module At (gauge : raw ≡ common) where
    module Read = Shared.Reading.Gauge marked common raw gauge Out.tail In.tail
      using (outgoing; incoming; factor; readback)
