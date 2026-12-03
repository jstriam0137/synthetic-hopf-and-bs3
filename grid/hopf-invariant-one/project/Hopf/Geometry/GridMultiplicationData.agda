{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridMultiplicationData where

-- One concrete finite carrier input for all four sphere dimensions.
-- All arithmetic, sign, unit and rectangular-assembly fields below are
-- constructed from checked definitions.  There is no cochain, sphere
-- realization, multiplication-on-S7, or assumed solid-region theorem here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; Dec×; yes; no)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Spheres.Index using
  (AlgebraCase; coordinate-dimension; sphere-dimension; dimension-successor)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridLabels
open import Hopf.Geometry.GridBoundary
import Hopf.Geometry.GridSigns as Signs
import Hopf.Geometry.GridCommonSign as Common
import Hopf.Geometry.GridUnitFacets as Unit
import Hopf.Geometry.GridBoxAssembly as Boxes

private
  choose-boundary-witness : {N n : ℕ} (p : Cell N n) → Boundary p → BoundaryWitness p
  choose-boundary-witness p boundary with boundary-witness-dec p
  ... | yes witness = witness
  ... | no absent = Empty.rec (PT.rec Empty.isProp⊥ absent boundary)

module Construction (a : AlgebraCase) where
  dimension : ℕ
  dimension = coordinate-dimension a

  sphereDimension : ℕ
  sphereDimension = sphere-dimension a

  module G = Signs.At a 64
  module C = Common.Mesh64 a
  module U = Unit.Mesh64 a

  Grid : Type₀
  Grid = G.Grid

  AmbientInput : Type₀
  AmbientInput = Grid × Grid

  ValidInput : AmbientInput → Type₀
  ValidInput p = Boundary (fst p) × Boundary (snd p)

  valid-input-prop : (p : AmbientInput) → isProp (ValidInput p)
  valid-input-prop p = isProp× (boundary-prop (fst p)) (boundary-prop (snd p))

  valid-input-dec : (p : AmbientInput) → Dec (ValidInput p)
  valid-input-dec p = Dec× (boundary-dec (fst p)) (boundary-dec (snd p))

  AmbientFace : AmbientInput → AmbientInput → Type₀
  AmbientFace p q = Face (fst p) (fst q) × Face (snd p) (snd q)

  ambient-face-prop : (p q : AmbientInput) → isProp (AmbientFace p q)
  ambient-face-prop p q = isProp× (face-prop (fst p) (fst q)) (face-prop (snd p) (snd q))

  ambient-face-dec : (p q : AmbientInput) → Dec (AmbientFace p q)
  ambient-face-dec p q = Dec× (face-dec (fst p) (fst q)) (face-dec (snd p) (snd q))

  ambient-face-refl : (p : AmbientInput) → AmbientFace p p
  ambient-face-refl p = face-refl (fst p) , face-refl (snd p)

  ambient-face-trans : {p q r : AmbientInput} → AmbientFace p q → AmbientFace q r → AmbientFace p r
  ambient-face-trans h k = face-trans (fst h) (fst k) , face-trans (snd h) (snd k)

  ambient-rank : AmbientInput → ℕ
  ambient-rank p = rank (fst p) + rank (snd p)

  ambient-rank-monotone : {p q : AmbientInput} → AmbientFace p q → ambient-rank p O.≤ ambient-rank q
  ambient-rank-monotone h = O.≤-+-≤ (rank-monotone (fst h)) (rank-monotone (snd h))

  ambient-rank-bound : (p : AmbientInput) → ambient-rank p O.≤ dimension + dimension
  ambient-rank-bound p = O.≤-+-≤ (rank-bound (fst p)) (rank-bound (snd p))

  AmbientProper : AmbientInput → AmbientInput → Type₀
  AmbientProper p q = AmbientFace p q × (ambient-rank p O.< ambient-rank q)

  ambient-proper-prop : (p q : AmbientInput) → isProp (AmbientProper p q)
  ambient-proper-prop p q = isProp× (ambient-face-prop p q) O.isProp≤

  ambient-proper-dec : (p q : AmbientInput) → Dec (AmbientProper p q)
  ambient-proper-dec p q = Dec× (ambient-face-dec p q) (O.<Dec (ambient-rank p) (ambient-rank q))

  ambient-weaken : {p q : AmbientInput} → AmbientProper p q → AmbientFace p q
  ambient-weaken = fst

  ambient-face-then-proper : {p q r : AmbientInput} → AmbientFace p q → AmbientProper q r → AmbientProper p r
  ambient-face-then-proper {p} {q} {r} h k =
    ambient-face-trans {p = p} {q = q} {r = r} h (fst k) ,
    O.≤<-trans (ambient-rank-monotone {p = p} {q = q} h) (snd k)

  valid-input-down : {p q : AmbientInput} → AmbientFace p q → ValidInput q → ValidInput p
  valid-input-down h valid = boundary-down (fst h) (fst valid) , boundary-down (snd h) (snd valid)

  Target : Type₀
  Target = BoundaryCell 128 dimension

  Input : Type₀
  Input = Target × Target

  underlying-input : Input → AmbientInput
  underlying-input p = fst (fst p) , fst (snd p)

  valid-input : (p : Input) → ValidInput (underlying-input p)
  valid-input p = snd (fst p) , snd (snd p)

  input-from-valid : (p : AmbientInput) → ValidInput p → Input
  input-from-valid p valid = (fst p , fst valid) , (snd p , snd valid)

  target-set : isSet Target
  target-set = boundary-cell-set 128 dimension

  input-set : isSet Input
  input-set = isSet× target-set target-set

  TargetFace : Target → Target → Type₀
  TargetFace x y = Face (fst x) (fst y)

  InputFace : Input → Input → Type₀
  InputFace p q = TargetFace (fst p) (fst q) × TargetFace (snd p) (snd q)

  target-face-prop : (x y : Target) → isProp (TargetFace x y)
  target-face-prop x y = face-prop (fst x) (fst y)

  input-face-prop : (p q : Input) → isProp (InputFace p q)
  input-face-prop p q = isProp× (target-face-prop (fst p) (fst q)) (target-face-prop (snd p) (snd q))

  input-face-dec : (p q : Input) → Dec (InputFace p q)
  input-face-dec p q = Dec× (face-dec (fst (fst p)) (fst (fst q)))
    (face-dec (fst (snd p)) (fst (snd q)))

  input-face-refl : (p : Input) → InputFace p p
  input-face-refl p = face-refl (fst (fst p)) , face-refl (fst (snd p))

  input-face-trans : {p q r : Input} → InputFace p q → InputFace q r → InputFace p r
  input-face-trans h k = face-trans (fst h) (fst k) , face-trans (snd h) (snd k)

  target-rank : Target → ℕ
  target-rank x = rank (fst x)

  input-rank : Input → ℕ
  input-rank p = target-rank (fst p) + target-rank (snd p)

  target-rank-bound : (x : Target) → target-rank x O.≤ sphereDimension
  target-rank-bound x = O.pred-≤-pred
    (subst (suc (target-rank x) O.≤_) (dimension-successor a) (boundary-rank (fst x) (snd x)))

  input-rank-bound : (p : Input) → input-rank p O.≤ sphereDimension + sphereDimension
  input-rank-bound p = O.≤-+-≤ (target-rank-bound (fst p)) (target-rank-bound (snd p))

  input-rank-monotone : {p q : Input} → InputFace p q → input-rank p O.≤ input-rank q
  input-rank-monotone h = O.≤-+-≤ (rank-monotone (fst h)) (rank-monotone (snd h))

  InputProper : Input → Input → Type₀
  InputProper p q = InputFace p q × (input-rank p O.< input-rank q)

  input-proper-prop : (p q : Input) → isProp (InputProper p q)
  input-proper-prop p q = isProp× (input-face-prop p q) O.isProp≤

  input-proper-dec : (p q : Input) → Dec (InputProper p q)
  input-proper-dec p q = Dec× (input-face-dec p q) (O.<Dec (input-rank p) (input-rank q))

  input-face-then-proper : {p q r : Input} → InputFace p q → InputProper q r → InputProper p r
  input-face-then-proper {p} {q} {r} h k =
    input-face-trans {p = p} {q = q} {r = r} h (fst k) ,
    O.≤<-trans (input-rank-monotone {p = p} {q = q} h) (snd k)

  source-stage : ℕ
  source-stage = suc (sphereDimension + sphereDimension)

  ambient-valid-rank-below : (p : AmbientInput) → ValidInput p → ambient-rank p O.< source-stage
  ambient-valid-rank-below p valid = O.suc-≤-suc (input-rank-bound (input-from-valid p valid))

  target-stage : ℕ
  target-stage = suc sphereDimension

  ambient-target-stage : ℕ
  ambient-target-stage = suc dimension

  ambient-target-rank-bound : (r : Grid) → rank r O.≤ dimension
  ambient-target-rank-bound = rank-bound

  ambient-target-rank-below : (r : Grid) → rank r O.< ambient-target-stage
  ambient-target-rank-below r = O.suc-≤-suc (rank-bound r)

  input-rank-below : (p : Input) → input-rank p O.< source-stage
  input-rank-below p = O.suc-≤-suc (input-rank-bound p)

  target-rank-below : (p : Target) → target-rank p O.< target-stage
  target-rank-below p = O.suc-≤-suc (target-rank-bound p)

  unit : Target
  unit = Unit.unit-cell a , Unit.unit-boundary a

  ambient-labels : AmbientInput → AxisLabels dimension
  ambient-labels p = G.product-labels (fst p) (snd p)

  ambient-output-box : AmbientInput → Box 128 dimension
  ambient-output-box p = rectangle-box 128 (chosen-mode (ambient-labels p))

  ambient-output-assembly : (p : AmbientInput) → Boxes.Assembly (ambient-output-box p)
  ambient-output-assembly p = Boxes.assemble dimension (ambient-output-box p)

  ambient-output-rank-below : (p : AmbientInput) (r : Grid) →
    Member (ambient-output-box p) r → rank r O.< ambient-target-stage
  ambient-output-rank-below p r member = ambient-target-rank-below r

  ambient-output-monotone : {p q : AmbientInput} → AmbientFace p q → (r : Grid) →
    Member (ambient-output-box p) r → Member (ambient-output-box q) r
  ambient-output-monotone {p} {q} h r member = labels-to-box (ambient-labels q) r
    (G.carrier-region-monotone (fst h) (snd h) r (box-to-labels (ambient-labels p) r member))

  valid-ambient-output-inside-boundary : (p : AmbientInput) → ValidInput p →
    (r : Grid) → Member (ambient-output-box p) r → Boundary r
  valid-ambient-output-inside-boundary p valid r member =
    C.inside-boundary (fst p) (snd p) (fst valid) (snd valid) r
      (box-to-labels (ambient-labels p) r member)

  labels : Input → AxisLabels dimension
  labels p = ambient-labels (underlying-input p)

  labels-nonempty : (p : Input) → HasLabel (labels p)
  labels-nonempty p = C.nonempty (fst (fst p)) (fst (snd p)) (snd (fst p)) (snd (snd p))

  output-box : Input → Box 128 dimension
  output-box p = ambient-output-box (underlying-input p)

  Carrier : Input → Grid → Type₀
  Carrier p = LabelsMember (labels p)

  carrier-prop : (p : Input) (r : Grid) → isProp (Carrier p r)
  carrier-prop p = labels-member-prop (labels p)

  carrier-to-box : (p : Input) (r : Grid) → Carrier p r → Member (output-box p) r
  carrier-to-box p = labels-to-box (labels p)

  box-to-carrier : (p : Input) (r : Grid) → Member (output-box p) r → Carrier p r
  box-to-carrier p = box-to-labels (labels p)

  carrier-inside-boundary : (p : Input) (r : Grid) → Carrier p r → Boundary r
  carrier-inside-boundary p = labels-inside-boundary (labels p) (labels-nonempty p)

  output-box-inside-boundary : (p : Input) (r : Grid) → Member (output-box p) r → Boundary r
  output-box-inside-boundary p r m = carrier-inside-boundary p r (box-to-carrier p r m)

  output-box-rank-below : (p : Input) (r : Grid) →
    Member (output-box p) r → rank r O.< target-stage
  output-box-rank-below p r m = target-rank-below (r , output-box-inside-boundary p r m)

  carrier-monotone : {p q : Input} → InputFace p q → (r : Grid) → Carrier p r → Carrier q r
  carrier-monotone h = G.carrier-region-monotone (fst h) (snd h)

  output-box-monotone : {p q : Input} → InputFace p q → (r : Grid) →
    Member (output-box p) r → Member (output-box q) r
  output-box-monotone {p} {q} h r m =
    carrier-to-box q r (carrier-monotone {p = p} {q = q} h r (box-to-carrier p r m))

  output-assembly : (p : Input) → Boxes.Assembly (output-box p)
  output-assembly p = Boxes.assemble dimension (output-box p)

  wall-labels : Target → AxisLabels dimension
  wall-labels x = U.input-facets (fst x)

  wall-labels-nonempty : (x : Target) → HasLabel (wall-labels x)
  wall-labels-nonempty x = choose-boundary-witness (fst x) (snd x)

  wall-box : Target → Box 128 dimension
  wall-box x = rectangle-box 128 (chosen-mode (wall-labels x))

  wall-box-here : (x : Target) → Member (wall-box x) (fst x)
  wall-box-here x = labels-to-box (wall-labels x) (fst x) (λ i s witness → witness)

  wall-box-inside-boundary : (x : Target) (r : Grid) → Member (wall-box x) r → Boundary r
  wall-box-inside-boundary x r m = labels-inside-boundary (wall-labels x) (wall-labels-nonempty x) r
    (box-to-labels (wall-labels x) r m)

  wall-box-monotone : {x y : Target} → TargetFace x y → (r : Grid) → Member (wall-box x) r → Member (wall-box y) r
  wall-box-monotone {x} {y} h r m = labels-to-box (wall-labels y) r
    (labels-region-antitone {L = wall-labels y} {K = wall-labels x}
      (λ i s witness → facet-down i s h witness) r (box-to-labels (wall-labels x) r m))

  wall-assembly : (x : Target) → Boxes.Assembly (wall-box x)
  wall-assembly x = Boxes.assemble dimension (wall-box x)

  left-unit-in-wall : (x : Target) (r : Grid) → Member (output-box (unit , x)) r → Member (wall-box x) r
  left-unit-in-wall x r m = labels-to-box (wall-labels x) r
    (U.left-unit-carrier-in-input-face (fst x) r (box-to-carrier (unit , x) r m))

  right-unit-in-wall : (x : Target) (r : Grid) → Member (output-box (x , unit)) r → Member (wall-box x) r
  right-unit-in-wall x r m = labels-to-box (wall-labels x) r
    (U.right-unit-carrier-in-input-face (fst x) r (box-to-carrier (x , unit) r m))
