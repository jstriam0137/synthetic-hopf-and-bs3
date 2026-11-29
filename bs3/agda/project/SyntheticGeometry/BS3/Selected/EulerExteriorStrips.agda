{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.EulerExteriorStrips where

-- Both actual exterior strips with their full pole caps.  The circle
-- paths are the retained coordinate paths of the original homotopies.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.EulerEdgeCylinder as Cylinder
import SyntheticGeometry.BS3.Selected.EulerExteriorObservation as Reading
import SyntheticGeometry.BS3.Selected.ObservationSquare as Observation
import SyntheticGeometry.BS3.Selected.ExteriorCancellation as E
import SyntheticGeometry.BS3.Selected.NormalizerWeightedEuler as W
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as Uniform

module O = Observation.Observation Input.Q (S.Susp C)
module U = Uniform.Transverse Bool using (at-north; at-south)

module Pieces (a b : C) where
  module P = Cylinder.Pieces a b
    using (p; s; before; after; central; real; imaginary)
  module Read = Reading.ReadExterior a b
    using (before-angle; after-angle; first-edge; enter-edge; exit-edge; last-edge;
      before-fixed; after-fixed)
  module BeforeMarks = O.Marked Read.first-edge Read.enter-edge
    (cong Reading.observe (funExt P.before))
  module Before = BeforeMarks.Compared
    (λ t → Reading.Normalized.positive (Read.before-angle t)) Read.before-fixed
  module AfterMarks = O.Marked Read.exit-edge Read.last-edge
    (cong Reading.observe (funExt P.after))
  module After = AfterMarks.Compared
    (λ t → Reading.Normalized.negative (Read.after-angle t)) Read.after-fixed

  before-north : P.before (J.inl true) ≡ refl
  before-north = Before.north-cap
  before-south : P.before (J.inl false) ≡ refl
  before-south = Before.south-cap
  after-north : P.after (J.inl true) ≡ refl
  after-north = After.north-cap
  after-south : P.after (J.inl false) ≡ refl
  after-south = After.south-cap

  before-square : (q : Input.Q)
    → E.change before-north before-south (Read.first-edge q) (Read.enter-edge q)
      (Cylinder.cylinder P.before (Input.arc q))
      ≡ (λ i j → S.merid (Read.before-angle i q) j)
  before-square = Before.square
  after-square : (q : Input.Q)
    → E.change after-north after-south (Read.exit-edge q) (Read.last-edge q)
      (Cylinder.cylinder P.after (Input.arc q))
      ≡ (λ i j → S.merid (Read.after-angle i q) (~ j))
  after-square = After.square

  central-north : P.central (J.inl true) ≡ S.merid (W.weight P.p S.north)
  central-north = cong (cong (W.weighted P.p)) U.at-north ∙ W.explicit P.p (J.inl true)
  central-south : P.central (J.inl false) ≡ sym (S.merid (W.weight P.p S.south))
  central-south = cong (cong (W.weighted P.p)) U.at-south
    ∙ cong sym (W.explicit P.p (J.inl false))
