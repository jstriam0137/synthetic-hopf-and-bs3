{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.CommonEquatorOrbit where

-- The circle of directions over all common axis/diagonal markings is
-- obtained from the actual two-sign classifier.  It is a total orbit
-- calculation, so no choice of a separate circle probe is involved.
open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
open import Cubical.HITs.S1 using (S¹)
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
import SyntheticGeometry.BS3.PlaneDimension as P
import SyntheticGeometry.BS3.Octahedral.SignedFlagTorsor as Flags

Square : TwoPointSets → Type₀
Square T = J.join (T .fst) (T .fst)

path-line : P.Projective.HP 1 ≃ Σ TwoPointSets Square
path-line = Σ-cong-equiv-snd λ T → isoToEquiv
  (J.Iso→joinIso (equivToIso (P.path-to-sign-equiv T)) (equivToIso (P.path-to-sign-equiv T)))

line-circle : Σ TwoPointSets Square ≃ S¹
line-circle = compEquiv (invEquiv path-line) P.line-circle

Equator : Flags.FlagBase → Type₀
Equator m = Square (Flags.labels m)

total-circle : Σ Flags.FlagBase Equator ≃ S¹
total-circle = compEquiv
  (Σ-cong-equiv-fst {B = Square} Flags.classifier) line-circle
