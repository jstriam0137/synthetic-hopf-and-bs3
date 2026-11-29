{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.BRWeightedDiagram where

-- The literal mixed cell of the original Cayley--Dickson product is
-- factored into the same weighted, fully marked BR longitude panel.
-- All vertex calibration transports and complete square images remain.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.JoinDiamond as BR
import SyntheticGeometry.BS3.Selected.HopfStage as H
import SyntheticGeometry.BS3.Selected.HopfProjection as Hopf
import SyntheticGeometry.BS3.Selected.CayleyDicksonDiagram as CD
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as D
import SyntheticGeometry.BS3.Selected.BRPhaseProjection as Phase
import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere as Hemisphere
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as Panel
import SyntheticGeometry.BS3.Selected.DiamondSquareNaturality as Natural
import SyntheticGeometry.BS3.Selected.EulerActionLongitudes as Angles

module Projection = CD.Projection Phase.ratio
module L = CD.Longitudes

phase : C → D.Packed C C
phase s = D.from-original S.south s S.north s (BR.Suspension.diamond Real s)

module Attached (a b c d : C) where
  module M = H.Quaternionic.Mixed a b c d
  raw-image : D.Packed C C
  raw-image = D.from-original (M.f S.south) (M.f M.s) (M.g S.north) (M.g M.s)
    (BR.Image.diamond M.f M.g S.south M.s S.north M.s (BR.Suspension.diamond Real M.s))
  attached : D.Packed C C
  attached = D.from-original (multiply a c) (multiply (negative d) (conjugate b))
    (multiply c b) (multiply (conjugate a) d) M.diamond

  attaching : raw-image ≡ attached
  attaching t = ((M.first t , M.second t) , (M.third t , M.fourth t)) ,
    BR.Shape.square C C (M.first t) (M.second t) (M.third t) (M.fourth t)
      (transport-filler (λ i → BR.Shape.Diamond C C
        (M.first i) (M.second i) (M.third i) (M.fourth i))
        (BR.Image.diamond M.f M.g S.south M.s S.north M.s (BR.Suspension.diamond Real M.s)) t)

  same-map : (z : J.join C C) → BR.Image.map M.f M.g z ≡ J.join→ M.f M.g z
  same-map (J.inl x) = refl
  same-map (J.inr y) = refl
  same-map (J.push x y i) = refl

  literal-image : raw-image ≡ D.map M.f M.g (phase M.s)
  literal-image = cong
      (λ sq → ((M.f S.south , M.f M.s) , (M.g S.north , M.g M.s)) , sq)
      (Natural.Mapping.natural (BR.Image.map M.f M.g) (BR.Suspension.diamond Real M.s)
        ∙ (λ t i j → same-map (phase M.s .snd i j) t))

  packed-factor : attached ≡ D.map M.f M.g (phase M.s)
  packed-factor = sym attaching ∙ literal-image

ratio-word : (c d : C) → Phase.ratio c d ≡ multiply d (conjugate c)
ratio-word c d = isoFunInjective (equivToIso (Hopf.Complex.H.right c)) _ _
  (secEq (Hopf.Complex.H.right c) d ∙ sym
    (associate d (conjugate c) c
      ∙ cong (multiply d) (conjugate-inverse c) ∙ unit-right d))

phase-index : (a b c d : C) → H.Quaternionic.Mixed.s a b c d ≡ Angles.index a b c d
phase-index a b c d = associate (multiply (conjugate c) (conjugate a)) d (conjugate b)
  ∙ Phase.interchange (conjugate c) (conjugate a) d (conjugate b)
  ∙ Phase.commute (multiply (conjugate c) d) (multiply (conjugate a) (conjugate b))
  ∙ cong₂ multiply (Phase.commute (conjugate a) (conjugate b)) (Phase.commute (conjugate c) d)
  ∙ cong₂ multiply (sym (conjugate-product a b)) (sym (ratio-word c d))

outer-coefficient : (a b : C) → multiply b (conjugate a) ≡ conjugate (Angles.outer a b)
outer-coefficient a b = sym (conjugate-product a (conjugate b)
  ∙ cong (λ z → multiply z (conjugate a)) (H.Quaternionic.conjugate-involutive b))

longitude-read : (a b c x y : C)
  → Phase.ratio (H.Quaternionic.Mixed.f a b c C-point x) (H.Quaternionic.Mixed.g a b c C-point y)
    ≡ Angles.weight a b (Hemisphere.angle x y)
longitude-read a b c x y = Phase.ratio-chart a b c x y
  ∙ cong (λ w → multiply w (Hemisphere.angle x y)) (outer-coefficient a b)

unmarked-factor : (a b c d : C)
  → L.frame Projection.cayley-dickson a b c d
    ≡ D.send (Angles.weight a b) (D.read-square Hemisphere.angle (phase (Angles.index a b c d)))
unmarked-factor a b c d = cong (D.read-square Phase.ratio) (A.packed-factor)
  ∙ D.read-map M.f M.g Phase.ratio (phase M.s)
  ∙ cong (λ l → D.read-square l (phase M.s)) (funExt (λ x → funExt (longitude-read a b c x)))
  ∙ sym (D.read-susp Hemisphere.angle (Angles.weight a b) (phase M.s))
  ∙ cong (λ s → D.send (Angles.weight a b) (D.read-square Hemisphere.angle (phase s))) (phase-index a b c d)
  where
  module M = H.Quaternionic.Mixed a b c d
  module A = Attached a b c d

pole : C → D.Angles C
pole s = ((S.north , S.south) , (s , S.invSusp s))

marked-phase : (s : C) → D.read-square Hemisphere.angle (phase s) ≡ (pole s , Panel.marked s)
marked-phase s t = angles t , transport-filler (λ i → D.SquareAt (angles i)) (Panel.raw-square s) t
  where
  angles : I → D.Angles C
  angles t = ((Hemisphere.upper S.north t , Hemisphere.diagonal-mark s t) ,
    (Hemisphere.upper s t , Hemisphere.lower-mark s t))

weighted : ((s : C) → Panel.MarkedSquare s) → C → C → C → C → D.Framed C
weighted panel a b c d = D.send (Angles.weight a b) (pole (Angles.index a b c d) , panel (Angles.index a b c d))

cd-frame : (a b c d : C) → L.frame Projection.cayley-dickson a b c d ≡ weighted Panel.marked a b c d
cd-frame a b c d = unmarked-factor a b c d
  ∙ cong (D.send (Angles.weight a b)) (marked-phase (Angles.index a b c d))
