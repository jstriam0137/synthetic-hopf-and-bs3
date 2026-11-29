{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.EulerCentralFrame where

-- Bind the unchanged central Euler rectangle to the exact row readings
-- used by its two exterior strips.  All comparisons retain complete
-- meridian paths and the marked square in the untruncated sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
open import SyntheticGeometry.BS3.Selected.BRPhaseProjection using (commute)
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.EulerCoordinates as Coordinates
import SyntheticGeometry.BS3.Selected.EulerEdgeCylinder as Cylinder
import SyntheticGeometry.BS3.Selected.EulerExteriorObservation as Reading
import SyntheticGeometry.BS3.Selected.EulerExteriorStrips as Strips
import SyntheticGeometry.BS3.Selected.NormalizerCentralRectangle as Rectangle
import SyntheticGeometry.BS3.Selected.NormalizerWeightedEuler as W
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as Uniform
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor
import SyntheticGeometry.BS3.Selected.SymmetryCoherence as Symmetry
import SyntheticGeometry.BS3.Selected.ExteriorCancellation as K
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as D
import SyntheticGeometry.BS3.Selected.EulerPastedDiagram as Euler
import SyntheticGeometry.BS3.Selected.EulerActionLongitudes as Angles
import SyntheticGeometry.BS3.Selected.WeightedComparison as Comparison

module U = Uniform.Transverse Bool using (X; mirror; at-north; at-south; moved-pole)

rotate-iso : (p : C) → Iso Input.Q Input.Q
rotate-iso p .Iso.fun = W.Rotation.A.rotate p
rotate-iso p .Iso.inv = W.Rotation.A.rotate (conjugate p)
rotate-iso p .Iso.sec q = sym (W.Rotation.A.multiply-action p (conjugate p) q)
  ∙ cong (λ c → W.Rotation.A.rotate c q) (commute p (conjugate p) ∙ conjugate-inverse p)
rotate-iso p .Iso.ret q = sym (W.Rotation.A.multiply-action (conjugate p) p q)
  ∙ cong (λ c → W.Rotation.A.rotate c q) (conjugate-inverse p)

paint-equivalence : (p : C) → Input.Y ≃ S.Susp C
paint-equivalence p = compEquiv
  (isoToEquiv (J.Iso→joinIso idIso (rotate-iso p))) Coordinates.read2-equivalence

module Pieces (a b : C) (q : Input.Q) where
  module P = Cylinder.Pieces a b using (p; s; central)
  module R = Reading.ReadExterior a b
    using (before-angle; after-angle; enter-edge; exit-edge)
  module F = Strips.Pieces a b using (central-north; central-south)
  module Rect = Rectangle.Rectangle P.p P.s q
    using (raw; first-axis; second-axis; native-rectangle; native-comparison; module Marked)

  paint = W.weighted P.p
  shifted = W.Rotation.A.rotate P.s q
  longitude = Coordinates.read shifted
  left-label = R.before-angle i1 q
  right-label = R.after-angle i0 q

  left-seam : left-label ≡ W.weight P.p longitude
  left-seam = Coordinates.rotation-coordinate P.p shifted
  right-seam : right-label ≡ W.weight P.p (S.invSusp longitude)
  right-seam = Coordinates.rotation-coordinate P.p (U.mirror shifted)
    ∙ cong (W.weight P.p) (Actual.Actual.reflected shifted ∙ refl)

  paint-direct : (w : Input.Q)
    → cong paint (Input.arc w) ≡ S.merid (Input.read (W.Rotation.A.rotate P.p w))
  paint-direct w = congFunct paint (J.push true w) (sym (J.push false w))
    ∙ sym (rUnit (S.merid (Input.read (W.Rotation.A.rotate P.p w))))

  paint-coordinate : (w : Input.Q)
    → paint-direct w ∙ cong S.merid (Coordinates.rotation-coordinate P.p w)
      ≡ W.explicit P.p w
  paint-coordinate w =
    cong (_∙ cong S.merid (Coordinates.rotation-coordinate P.p w))
      (Functor.with-tail (W.Rotation.Zturn P.p) Input.read2
        (J.push true w) (sym (J.push false w))
        (sym (rUnit (S.merid (Input.read (W.Rotation.A.rotate P.p w))))))
    ∙ sym (assoc (cong (cong Input.read2) (W.turn-arc P.p w))
      (Actual.Actual.edge (W.Rotation.A.rotate P.p w))
      (cong S.merid (Coordinates.rotation-coordinate P.p w)))

  enter-direct : cong (paint ∘ W.Rotation.Zturn P.s) (Input.arc q) ≡ S.merid left-label
  enter-direct = congFunct (paint ∘ W.Rotation.Zturn P.s)
    (J.push true q) (sym (J.push false q)) ∙ sym (rUnit (S.merid left-label))

  enter-computes : R.enter-edge q ≡ enter-direct
  enter-computes = cong (_∙ sym (rUnit (S.merid left-label)))
    (sym (rUnit (congFunct (paint ∘ W.Rotation.Zturn P.s)
      (J.push true q) (sym (J.push false q)))))

  enter-reading : R.enter-edge q ∙ cong S.merid left-seam
    ≡ Rect.first-axis ∙ W.explicit P.p shifted
  enter-reading = cong (_∙ cong S.merid left-seam)
      (enter-computes ∙ Functor.with-tail (W.Rotation.Zturn P.s) paint
        (J.push true q) (sym (J.push false q)) (sym (rUnit (S.merid left-label))))
    ∙ sym (assoc Rect.first-axis (paint-direct shifted) (cong S.merid left-seam))
    ∙ cong (Rect.first-axis ∙_) (paint-coordinate shifted)

  negative-direct : (w : Input.Q)
    → cong (paint ∘ U.X not) (Input.arc w)
      ≡ sym (S.merid (Input.read (W.Rotation.A.rotate P.p (U.mirror w))))
  negative-direct w = congFunct (paint ∘ U.X not)
    (J.push true w) (sym (J.push false w))
    ∙ Reading.Normalized.inverse-trim
      (S.merid (Input.read (W.Rotation.A.rotate P.p (U.mirror w))))

  negative-to-flip : (w : Input.Q)
    → negative-direct w ≡ cong (cong paint) (Uniform.arc-flip U.mirror w)
      ∙ cong sym (paint-direct (U.mirror w))
  negative-to-flip w = Functor.with-tail (U.X not) paint
      (J.push true w) (sym (J.push false w)) trim
    ∙ cong (mapped ∙_)
      (Symmetry.inverse-with-tail (paint-equivalence P.p)
        (J.push true (U.mirror w)) (sym (J.push false (U.mirror w)))
        (sym (rUnit meridian)) trim (Reading.Normalized.inverse-trim-coherence meridian))
    ∙ assoc mapped reflected (cong sym (paint-direct (U.mirror w)))
    ∙ cong (_∙ cong sym (paint-direct (U.mirror w)))
      (sym (congFunct (cong paint)
        (congFunct (U.X not) (J.push true w) (sym (J.push false w)))
        (sym (symDistr (J.push true (U.mirror w)) (sym (J.push false (U.mirror w)))))))
    where
    meridian = S.merid (Input.read (W.Rotation.A.rotate P.p (U.mirror w)))
    trim = Reading.Normalized.inverse-trim meridian
    mapped = cong (cong paint)
      (congFunct (U.X not) (J.push true w) (sym (J.push false w)))
    reflected = cong (cong paint)
      (sym (symDistr (J.push true (U.mirror w)) (sym (J.push false (U.mirror w)))))

  negative-coordinate : (w : Input.Q) {c : C}
    (h : W.weight P.p (Input.read w) ≡ c)
    → cong sym (paint-direct w)
        ∙ cong (sym ∘ S.merid) (Coordinates.rotation-coordinate P.p w ∙ h)
      ≡ cong sym (W.explicit P.p w ∙ cong S.merid h)
  negative-coordinate w h = sym (congFunct sym (paint-direct w)
      (cong S.merid (Coordinates.rotation-coordinate P.p w ∙ h)))
    ∙ cong (cong sym)
      (cong (paint-direct w ∙_) (congFunct S.merid (Coordinates.rotation-coordinate P.p w) h)
        ∙ assoc (paint-direct w) (cong S.merid (Coordinates.rotation-coordinate P.p w)) (cong S.merid h)
        ∙ cong (_∙ cong S.merid h) (paint-coordinate w))

  exit-direct : cong (paint ∘ U.X not ∘ W.Rotation.Zturn P.s) (Input.arc q)
    ≡ sym (S.merid right-label)
  exit-direct = congFunct (paint ∘ U.X not ∘ W.Rotation.Zturn P.s)
    (J.push true q) (sym (J.push false q))
    ∙ Reading.Normalized.inverse-trim (S.merid right-label)

  exit-computes : R.exit-edge q ≡ exit-direct
  exit-computes = cong (_∙ Reading.Normalized.inverse-trim (S.merid right-label))
    (sym (rUnit (congFunct (paint ∘ U.X not ∘ W.Rotation.Zturn P.s)
      (J.push true q) (sym (J.push false q)))))

  exit-basic : R.exit-edge q
    ≡ cong sym Rect.second-axis
      ∙ (cong (cong paint) (Uniform.arc-flip U.mirror shifted)
        ∙ cong sym (paint-direct (U.mirror shifted)))
  exit-basic = exit-computes
    ∙ Functor.with-tail (W.Rotation.Zturn P.s) (paint ∘ U.X not)
      (J.push true q) (sym (J.push false q))
      (Reading.Normalized.inverse-trim (S.merid right-label))
    ∙ cong (cong sym Rect.second-axis ∙_) (negative-to-flip shifted)

  exit-reading : R.exit-edge q ∙ cong (sym ∘ S.merid) right-seam
    ≡ cong sym Rect.second-axis
      ∙ (cong (cong paint) (Uniform.arc-flip U.mirror shifted)
        ∙ cong sym (W.explicit P.p (U.mirror shifted)
          ∙ cong S.merid (cong (W.weight P.p) (Actual.Actual.reflected shifted ∙ refl))))
  exit-reading = cong (_∙ cong (sym ∘ S.merid) right-seam) exit-basic
    ∙ sym (assoc (cong sym Rect.second-axis)
      (cong (cong paint) (Uniform.arc-flip U.mirror shifted)
        ∙ cong sym (paint-direct (U.mirror shifted)))
      (cong (sym ∘ S.merid) right-seam))
    ∙ cong (cong sym Rect.second-axis ∙_)
      (sym (assoc (cong (cong paint) (Uniform.arc-flip U.mirror shifted))
        (cong sym (paint-direct (U.mirror shifted))) (cong (sym ∘ S.merid) right-seam))
        ∙ cong (cong (cong paint) (Uniform.arc-flip U.mirror shifted) ∙_)
          (negative-coordinate (U.mirror shifted)
            (cong (W.weight P.p) (Actual.Actual.reflected shifted ∙ refl))))

  -- Flatten the three whole-square transports used by the native
  -- rectangle.  Only unit and associativity coherences of the markings
  -- are simplified; the interior square is never truncated.
  module Marked = Rect.Marked longitude refl

  north-label = W.weight P.p S.north
  south-label = W.weight P.p S.south
  north-native = cong (cong paint) U.at-north
  south-native = cong (cong paint) U.at-south
  outgoing-axis = cong sym Rect.second-axis
  outgoing-flip = cong (cong paint) (Uniform.arc-flip U.mirror shifted)
  reflected-coordinate = cong (W.weight P.p) (Actual.Actual.reflected shifted ∙ refl)
  outgoing-mark = cong sym (W.explicit P.p (U.mirror shifted)
    ∙ cong S.merid reflected-coordinate)

  normalized-left = Rect.first-axis ∙ W.explicit P.p shifted
  normalized-right = outgoing-axis ∙ (outgoing-flip ∙ outgoing-mark)

  normalized-square : W.SquareAt P.p longitude
  normalized-square = K.change F.central-north F.central-south
    normalized-left normalized-right Rect.raw

  rectangle-flatten : Marked.marked-rectangle ≡ normalized-square
  rectangle-flatten =
    cong (K.change (W.explicit P.p (J.inl true))
      (cong sym (W.explicit P.p (J.inl false)))
      (W.explicit P.p shifted ∙ refl) outgoing-mark)
      (K.compose-change refl refl Rect.first-axis outgoing-axis
        north-native south-native refl outgoing-flip Rect.raw)
    ∙ K.compose-change (refl ∙ north-native) (refl ∙ south-native)
      (Rect.first-axis ∙ refl) (outgoing-axis ∙ outgoing-flip)
      (W.explicit P.p (J.inl true)) (cong sym (W.explicit P.p (J.inl false)))
      (W.explicit P.p shifted ∙ refl) outgoing-mark Rect.raw
    ∙ (λ i → K.change
      (cong (_∙ W.explicit P.p (J.inl true)) (sym (lUnit north-native)) i)
      (cong (_∙ cong sym (W.explicit P.p (J.inl false))) (sym (lUnit south-native)) i)
      (cong₂ _∙_ (sym (rUnit Rect.first-axis)) (sym (rUnit (W.explicit P.p shifted))) i)
      (sym (assoc outgoing-axis outgoing-flip outgoing-mark) i) Rect.raw)

  center-square : D.SquareAt ((north-label , south-label) , (left-label , right-label))
  center-square = K.change F.central-north F.central-south
    (R.enter-edge q) (R.exit-edge q) Rect.raw

  center-frame : D.Framed C
  center-frame = ((north-label , south-label) , (left-label , right-label)) , center-square

  seam-frame : center-frame ≡
    (((north-label , south-label) ,
      (W.weight P.p longitude , W.weight P.p (S.invSusp longitude))) ,
      K.change refl refl (cong S.merid left-seam) (cong (sym ∘ S.merid) right-seam)
        center-square)
  seam-frame i = ((north-label , south-label) , (left-seam i , right-seam i)) ,
    K.change-filler refl refl (cong S.merid left-seam)
      (cong (sym ∘ S.merid) right-seam) center-square i

  seams-close : K.change refl refl (cong S.merid left-seam)
      (cong (sym ∘ S.merid) right-seam) center-square
    ≡ normalized-square
  seams-close = K.compose-change F.central-north F.central-south
      (R.enter-edge q) (R.exit-edge q) refl refl
      (cong S.merid left-seam) (cong (sym ∘ S.merid) right-seam) Rect.raw
    ∙ (λ i → K.change (rUnit F.central-north (~ i)) (rUnit F.central-south (~ i))
      (enter-reading i) (exit-reading i) Rect.raw)

  center-reading : center-frame ≡ Comparison.weighted P.p longitude
  center-reading = seam-frame
    ∙ cong (λ square → ((north-label , south-label) ,
        (W.weight P.p longitude , W.weight P.p (S.invSusp longitude))) , square)
      (seams-close ∙ sym rectangle-flatten ∙ Marked.computes)

-- Exact producer consumed by WeightedComparison.Comparison.  The inner
-- phase deliberately retains the original double conjugation.
central : (a b c d : C) → Euler.At.center-frame a b c d
  ≡ Comparison.weighted (Angles.outer a b)
    (Input.read (W.Rotation.A.rotate (multiply a (conjugate (conjugate b)))
      (Input.longitude (Input.ratio c d))))
central a b c d = Pieces.center-reading a (conjugate b) (Euler.q c d)
