{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisHalfWalkLabels where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Relation.Nullary using (isProp¬)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as G
import SyntheticGeometry.BS3.Cellular.GraphFamily as GF
import SyntheticGeometry.BS3.Cellular.DirectedNaturality as N
import SyntheticGeometry.BS3.Cellular.DirectedOpposite as O
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W
import SyntheticGeometry.BS3.Cellular.PolygonAdvance as Advance
import SyntheticGeometry.BS3.Octahedral.AxisPolygonPeriod as P
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as A
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.SignReflection as Flip
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-set)

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open P.Marked U i s public
  set-corner : isSet Corner
  set-corner = isSetΣ (isSetΣ axes-set (λ _ → isProp→isSet (isProp¬ _)))
    (λ j → two-set (signs-locally U (fst j)))
  set-side : isSet Side
  set-side = isSetΠ (λ j → two-set (signs-locally U (fst j)))
  system : N.System Corner Side Dart
  N.corner system = corner-of
  N.side system = fst
  N.outgoing system = square-outgoing
  N.corner-beta system = Directed.outgoing-corner
  N.side-beta system = Directed.outgoing-side
  unique : (d e : Dart) → corner-of d ≡ corner-of e → fst d ≡ fst e → d ≡ e
  unique d e p q = cong₂ (λ (u : Side) (j : Others) → u , j) q (cong fst p)
  flip-corner-twice : (x : Corner) → flip-corner (flip-corner x) ≡ x
  flip-corner-twice (j , a) = cong (j ,_) (Flip.flip-twice U (fst j) a)
  flip-side-twice : (u : Side) → flip-side (flip-side u) ≡ u
  flip-side-twice u = funExt λ j → Flip.flip-twice U (fst j) (u j)
  flip-dart-twice : (d : Dart) → flip-dart (flip-dart d) ≡ d
  flip-dart-twice (u , j) = cong (_, j) (flip-side-twice u)
  abstract
    corner-reflection-is-equiv : isEquiv flip-corner
    corner-reflection-is-equiv = snd (isoToEquiv (iso flip-corner flip-corner flip-corner-twice flip-corner-twice))
    side-reflection-is-equiv : isEquiv flip-side
    side-reflection-is-equiv = snd (isoToEquiv (iso flip-side flip-side flip-side-twice flip-side-twice))
    dart-reflection-is-equiv : isEquiv flip-dart
    dart-reflection-is-equiv = snd (isoToEquiv (iso flip-dart flip-dart flip-dart-twice flip-dart-twice))
  corner-reflection : Corner ≃ Corner
  corner-reflection = flip-corner , corner-reflection-is-equiv
  side-reflection : Side ≃ Side
  side-reflection = flip-side , side-reflection-is-equiv
  dart-reflection : Dart ≃ Dart
  dart-reflection = flip-dart , dart-reflection-is-equiv
