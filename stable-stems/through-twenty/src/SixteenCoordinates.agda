{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenCoordinates where

-- A second set of coordinates adapted to desuspension and right η.
-- The complementary detector is normalized using the marked Adams basis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
open import StableStems.Range using (module Stem)
open import PlaneComplement using (Plane; Bit; one; zero)
open import SixteenUpperParity using (Stable)
open import SixteenCanonicalLine using (y)
open import SixteenRimParity using (parity; right; by-eta)
open import SixteenMarked using (stable)
open import SixteenDetector public using (bit; reads)
import SixteenDetector as D

private module C = D.At (stable 0)

detector : GroupHom Stable Bit
detector = C.detector

basis : GroupEquiv Plane Stable
basis = C.basis

abstract
  detects : fst detector y ≡ one
  detects = C.detects

  separate : (x z : fst Stable) → fst parity x ≡ fst parity z →
    fst detector x ≡ fst detector z → x ≡ z
  separate = C.separate

  first : fst (fst basis) (one , zero) ≡ y
  first = C.axis

  eta : (x : fst (Stem.G 15 0)) →
    right x ≡ fst (fst basis) (fst detector (right x) , zero)
  eta x = sym (secEq (fst C.basis) (right x))
    ∙ cong (fst (fst basis)) (C.coordinates (right x) ∙ ≡-× refl (D.D.even (right x) (by-eta x)))

open C public using (chart; coordinates; joint; transverse; outside; normalized; transverse-axis)
