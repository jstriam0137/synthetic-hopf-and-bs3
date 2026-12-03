{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17SelfSmashHopfWitnesses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import HopfInvariantOne.Geometry.HSpaceFirstLineWitness as Hopf
import HopfInvariantOne.Geometry.SphereSmashSquareDetection as Detect
import HopfInvariantOne.Geometry.ConjugatedSphereArrow as C
import HopfInvariantOne.Geometry.Degree17SelfSmashArrows as Ar
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)

module At (hs : HSpace (S₊∙ 7)) where
  private module H = Hopf.HopfMap 6 hs 18 using (chosen; module T)
  α : S₊∙ 37 →∙ S₊∙ 30
  α = H.chosen .fst
  module A = Ar.At α using (inside; outside; lower; upper; compose; self)
  private module D = Detect.Arrow α 30 8 H.T.bound (H.chosen .snd) using (bound; left; right)
  open D public using (bound)
  abstract
    lower-detects : Witness (cofib∙ (A.lower .fst)) 60 8 (D.bound 30)
    lower-detects = C.At.detection (Ar.orient 37 30) (Ar.orient 30 30) A.outside 60 8 (D.bound 30) (D.left 30)
    upper-detects : Witness (cofib∙ (A.upper .fst)) 67 8 (D.bound 37)
    upper-detects = C.At.detection (Ar.orient 37 37) (Ar.orient 37 30) A.inside 67 8 (D.bound 37) (D.right 37)
