{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.NormalizerCentralRectangle where

-- The complete central rectangle of the unchanged Euler action.  First
-- change the actual rotated meridian parameter, then its four native
-- edges, and finally the explicit weighted meridian markings.  Every
-- change acts on the whole square in the untruncated sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.EulerCoordinates as E
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as Uniform
import SyntheticGeometry.BS3.Selected.EulerEdgeCylinder as Cylinder
import SyntheticGeometry.BS3.Selected.NormalizerWeightedEuler as W
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges

module U = Uniform.Transverse Bool
  using (X; move; mirror; raw; native; at-north; moved-pole)

central : (p a : C) (z : Input.Y)
  → W.weighted p (W.Rotation.Zturn a z)
    ≡ W.weighted p (U.X not (W.Rotation.Zturn a z))
central p a z = cong (W.weighted p) (Cylinder.motion (W.Rotation.Zturn a z))

selected-motion : (p a : C) (z : Input.Y)
  → central p a z
    ≡ cong (W.weighted p) (sym (Cylinder.R.Xsweep (W.Rotation.Zturn a z)))
      ∙ cong (W.weighted p) (Cylinder.adjust (W.Rotation.Zturn a z))
selected-motion p a z = cong (cong (W.weighted p))
    (Cylinder.core-motion (W.Rotation.Zturn a z))
  ∙ congFunct (W.weighted p)
      (sym (Cylinder.R.Xsweep (W.Rotation.Zturn a z)))
      (Cylinder.adjust (W.Rotation.Zturn a z))

pieces-central : (a b : C) (z : Input.Y)
  → central (multiply a b) (multiply a (conjugate b)) z
    ≡ Cylinder.Pieces.central a b z
pieces-central a b z = refl

module Rectangle (p a : C) (q : E.Q) where
  shifted = W.Rotation.A.rotate a q
  paint = W.weighted p

  raw : R.Oriented
    (cong paint (sym (U.move (J.inl true))))
    (cong paint (U.move (J.inl false)))
    (cong (paint ∘ W.Rotation.Zturn a) (Uniform.arc q))
    (sym (cong (paint ∘ U.X not ∘ W.Rotation.Zturn a) (Uniform.arc q)))
  raw = Cylinder.cylinder (central p a) (Uniform.arc q)

  first-axis : cong (paint ∘ W.Rotation.Zturn a) (Uniform.arc q)
    ≡ cong paint (Uniform.arc shifted)
  first-axis = cong (cong paint) (W.turn-arc a q)
  second-axis : sym (cong (paint ∘ U.X not ∘ W.Rotation.Zturn a) (Uniform.arc q))
    ≡ cong paint (sym (cong (U.X not) (Uniform.arc shifted)))
  second-axis = cong (λ r → sym (cong (paint ∘ U.X not) r)) (W.turn-arc a q)

  parameter-cube : PathP
    (λ t → R.Oriented
      (cong paint (sym (U.move (J.inl true))))
      (cong paint (U.move (J.inl false)))
      (first-axis t) (second-axis t))
    raw (R.map-square paint (U.raw shifted))
  parameter-cube t i j = paint (Cylinder.motion (W.turn-arc a q t j) i)

  parameter-change : Edges.change refl refl first-axis second-axis raw
    ≡ R.map-square paint (U.raw shifted)
  parameter-change = fromPathP parameter-cube

  native-rectangle : R.Oriented
    (cong paint (Uniform.arc (J.inl true)))
    (cong paint (Uniform.arc (J.inl false)))
    (cong paint (Uniform.arc shifted))
    (cong paint (Uniform.arc (U.mirror shifted)))
  native-rectangle = Edges.change
    (cong (cong paint) U.at-north)
    (cong (cong paint) (U.moved-pole false)) refl
    (cong (cong paint) (cong sym (Uniform.arc-flip U.mirror shifted)))
    (Edges.change refl refl first-axis second-axis raw)

  native-comparison : native-rectangle ≡ R.map-square paint (U.native shifted)
  native-comparison = cong
      (Edges.change (cong (cong paint) U.at-north)
        (cong (cong paint) (U.moved-pole false)) refl
        (cong (cong paint) (cong sym (Uniform.arc-flip U.mirror shifted))))
      parameter-change
    ∙ sym (Edges.map-change paint U.at-north (U.moved-pole false) refl
        (cong sym (Uniform.arc-flip U.mirror shifted)) (U.raw shifted))

  module Marked (s : C) (cal : E.read shifted ≡ s) where
    module Target = W.At p shifted s cal

    frame : R.Oriented
        (cong paint (Uniform.arc (J.inl true)))
        (cong paint (Uniform.arc (J.inl false)))
        (cong paint (Uniform.arc shifted))
        (cong paint (Uniform.arc (U.mirror shifted)))
      → W.SquareAt p s
    frame = Edges.change (W.explicit p (J.inl true)) (W.explicit p (J.inl false))
      (W.explicit p shifted ∙ cong S.merid (cong (W.weight p) cal))
      (W.explicit p (U.mirror shifted)
        ∙ cong S.merid (cong (W.weight p) Target.reflection))

    marked-rectangle : W.SquareAt p s
    marked-rectangle = frame native-rectangle

    computes : marked-rectangle ≡ W.send p s
    computes = cong frame native-comparison ∙ Target.computes
