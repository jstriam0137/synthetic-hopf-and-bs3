{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Algebra.ProjectiveBinomialSquareGroups as Bin
import HopfInvariantOne.Geometry.UniversalProjectiveRead as Read
import HopfInvariantOne.Geometry.DyadicSpanReflection as Shift
import HopfInvariantOne.Geometry.Degree16UniversalDescent as D
import HopfInvariantOne.Geometry.Degree16TwelveNaturality as Natural
import HopfInvariantOne.Geometry.Degree16TwelveDyadicTerms as Twelve
open import HopfInvariantOne.Geometry.GradedSquareSpan using (SquareMap; SquareGroups)
open SquareGroups
open SquareMap
open Twelve.Index

M = Shift.shiftBy 16 (D.M 16)
G = M .groups 16
module Low = Twelve.At M (D.root 16) using (read; value; Covers)
private
  P = Shift.shiftBy 16 Read.projective
  B = Shift.shiftBy 16 Bin.binary
  f = Shift.shiftMap 16 (Read.At.map 16 (RP.gen 16))
  b = Shift.shiftMap 16 Bin.realize
  root-read : f .component 0 .fst (D.root 16) ≡ RP.gen 16
  root-read = cong (f .component 0 .fst) (transportRefl (Read.At.fund 16)) ∙ Read.At.fundamental 16 (RP.gen 16)
  module F = Natural.At {M} {P} f (D.root 16) (RP.gen 16) root-read
  module I = Natural.At {B} {P} b true (RP.gen 16) refl
  rp-read : AbGroupHom (P .groups 16) ℤ/2
  rp-read = Iso.fun (Ring.HⁿRP∞≅ℤ/2 32 .fst) , Ring.HⁿRP∞≅ℤ/2 32 .snd
  coordinate = compGroupHom rp-read (GroupEquiv→GroupHom Bits.binary)
  section : (e : Bool) → coordinate .fst (RP.bit 32 e) ≡ e
  section false = IsGroupHom.pres1 (coordinate .snd)
  section true = cong (Bits.binary .fst .fst) (cong (rp-read .fst) (sym (Ring.eRP∞^-isGen 32)) ∙ Iso.sec (Ring.HⁿRP∞≅ℤ/2 32 .fst) fone)

probe : AbGroupHom G AC.Scalars
probe = compGroupHom (f .component 16) coordinate
indicator : Twelve.Index → Bool
indicator w16 = true
indicator _ = false
private
  binary-value : (j : Twelve.Index) → Twelve.At.value B true j ≡ indicator j
  binary-value w9-4-2-1 = refl
  binary-value w10-4-2 = refl
  binary-value w10-5-1 = refl
  binary-value w11-4-1 = refl
  binary-value w11-5 = refl
  binary-value w12-3-1 = refl
  binary-value w12-4 = refl
  binary-value w13-2-1 = refl
  binary-value w13-3 = refl
  binary-value w14-2 = refl
  binary-value w15-1 = refl
  binary-value w16 = refl
abstract
  on-generator : (j : Twelve.Index) → probe .fst (Low.value j) ≡ indicator j
  on-generator j = cong (coordinate .fst) (F.value j ∙ sym (I.value j)) ∙ section _ ∙ binary-value j
