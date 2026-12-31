{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenCriticalHopf where

-- The two James coordinates on π_31(S^16). The signed Whitehead
-- square has Hopf invariant of absolute value two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int using (abs)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
import HopfKernel.WhiteheadSquare as Squares
import HopfKernel.Brunerie as B
import SuspendedHopfInvariant as Suspension
import CriticalHopfParity as Parity

open Suspension.At 13 public using (first; first-invariant)
module W = B.Critical 14
private
  module I = Squares.Whitehead.Even 14 (invIso (IsoSphereJoin 15 15)) refl tt
  module J = Suspension.Coordinate.InRange 13 (13 , refl) (13 , refl)

H = GroupHom-HopfInvariant-π' 14
x = W.square
A = W.G

abstract
  absolute : abs (fst H x) ≡ 2
  absolute = I.whitehead-invariant

open Parity.At first W.E H x absolute first-invariant J.coord J.exact
  W.suspension-onto W.multiple→kernel W.kernel→multiple public
  using (NoOne; Even; even; onto; lift-zero; cancel; module Detect)
