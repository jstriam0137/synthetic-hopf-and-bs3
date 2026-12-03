{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteFreeLayerGeneratorExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Algebra.FiniteBooleanWordBasis as Flat
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as C
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw
import HopfInvariantOne.Geometry.FiniteGradedFreeLayer as Shift
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Word
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (t : ℕ) (inside : t ≤ w) where
    private module L = T.Layer layer using (L; obs; offset; degree; a; k; weak; minimum; simple; stable; upper)
    open EMCoordinates L.L using (count; degree)
    private
      d = L.a + t
      module E = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (layer; module In)
      module R = E.In d (L.stable t inside) (L.upper t inside) using (module B; read; actual; selected; elsewhere)
      dec = isFinSet→Discrete R.B.finite
      module S = C.Canonical R.B.Label dec Word.F₂
    Labels = R.B.Label
    H = coHomRedGr d ℤ/2 E.layer
    actual : Labels → H .fst
    actual = R.actual
    open Flat.At H Labels R.B.finite R.read actual R.selected R.elsewhere public using (chart; computes; module To)
    module Graded (Y : ℕ → AbGroup ℓ-zero) (two : Bit.Line.Two (Y t))
      (action : (g e : ℕ) → A.BasisWord e → Y g .fst → Y (g + e) .fst)
      (generators : (j : Fin count) → Y (L.offset j) .fst) where
      private
        image : Labels → Y t .fst
        image (j , v) = subst (λ u → Y u .fst) (z .snd .snd)
          (action (L.offset j) (W.degree (z .fst)) (z .fst , z .snd .fst , refl) (generators j))
          where z = Shift.Shift.lower L.a (L.offset j) (degree j) t (L.degree j) v
      open To.Named (Y t) two image public using (extend; evaluates)
