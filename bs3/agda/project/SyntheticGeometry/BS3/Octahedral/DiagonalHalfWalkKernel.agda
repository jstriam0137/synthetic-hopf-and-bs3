{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalkKernel where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (isSet⊎)
open import Cubical.Relation.Nullary using (Discrete; isProp¬)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Cellular.HalfWalkCalibration as HC
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as DI
import SyntheticGeometry.BS3.Cellular.DirectedNaturality as N
import SyntheticGeometry.BS3.Cellular.DirectedOpposite as O
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as Inc
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as Ref
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (setA : isSet A) (sides : PT.∥ Side ≃ Bool ∥₁) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁)
  (decide : Discrete Side) (next : A → A)
  (ci : isEquiv (Inc.Mixed.corner-map A Side L (λ j → fst (k j)) decide next))
  (fi : isEquiv (Inc.Mixed.face-map A Side L (λ j → fst (k j)) decide next)) where
  module Incidence = Inc.Mixed A Side L (λ j → fst (k j)) decide next
  open Incidence public using (Corner; Face; Dart; corner; face; module Model)
  module Directed = DI.Oriented Corner Face Dart corner face Incidence.bit ci fi
  open Directed public using (Node)
  set-corner : isSet Corner
  set-corner = isSetΣ (isSetΣ setA (λ m → isSetΠ λ j → two-set (signs (fst j))))
    (λ _ → isProp→isSet (isProp¬ _))
  set-face : isSet Face
  set-face = isSetΣ (isSetΠ λ j → two-set (signs j)) (λ _ → isProp→isSet (isProp¬ _))
  module Reflection = Ref.WithSigns A Side L k sides signs
  system : N.System Corner Face Dart
  N.corner system = corner
  N.side system = face
  N.outgoing system = Directed.outgoing-equiv
  N.corner-beta system = Directed.outgoing-corner
  N.side-beta system = Directed.outgoing-side
  module Opposite = O.Opposite set-corner set-face system Model.incidence-unique
    Reflection.corner-equivalence Reflection.face-equivalence Reflection.dart-equivalence
    Reflection.corner-readback Reflection.face-readback
  module C = N.System.Chart system
  module Calibration = HC.Calibrate set-corner set-face system Model.incidence-unique
    Reflection.corner-equivalence Reflection.face-equivalence Reflection.dart-equivalence
    Reflection.corner-readback Reflection.face-readback
