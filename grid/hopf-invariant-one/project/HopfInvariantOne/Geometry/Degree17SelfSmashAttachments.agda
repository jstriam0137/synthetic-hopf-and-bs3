{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17SelfSmashAttachments where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import HopfInvariantOne.Geometry.Degree17DetectedAttachmentPair public using (Pair; module Fields)
import HopfInvariantOne.Geometry.Degree17SelfSmashHopfWitnesses as Both
import HopfInvariantOne.Geometry.Degree17SelfSmashZero as Twice

module Supply (hs : HSpace (S₊∙ 7)) where
  private module W = Both.At hs using (α; module A; bound; lower-detects; upper-detects)
  abstract
    make : Pair
    make = W.A.lower , W.A.upper , W.bound 30 , W.bound 37 , W.lower-detects , W.upper-detects , Twice.At.absolute-zero W.α

actual : HSpace (S₊∙ 7) → Pair
actual = Supply.make
