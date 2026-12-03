{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteGeometricBarAdvance where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Tower)
  module At {h : ℕ} {X : Pointed₀} (tower : T.Tower (3 + h) X) (range : G.Cutoffs) (s : ℕ) where
    private
      module Row = Ext.Window.Row base w room (tower .snd .snd .fst) range (suc (suc s)) using (module L; module Y; Values; module By; module Generator)
      module L = Row.L using (L; offset; within)
      module B (t : ℕ) = Bar.In range t using (free-leading; differential; extra; lift-cycle)
    module In (t : ℕ) (b : t ≤ w) where
      private module R = Exact.Window.Triple.In base w room {h = h} {X = X} tower t b using (d; module Q; differential-square-zero)
      module D = R.Q.D using (module First; module Next)
      A M C : AbGroup ℓ-zero
      A = coHomRedGr R.d ℤ/2 D.First.F.Cofiber
      M = coHomRedGr (suc R.d) ℤ/2 D.First.Q.Cofiber
      C = coHomRedGr (suc (suc R.d)) ℤ/2 D.Next.Q.Cofiber
      d : AbGroupHom A M
      d = D.First.differential
      e : AbGroupHom M C
      e = D.Next.differential
      squared : (x : A .fst) → e .fst (d .fst x) ≡ AbGroupStr.0g (C .snd)
      squared = R.differential-square-zero
    module Out (f : (t : ℕ) (b : t ≤ w) → AbGroupHom (In.M t b) (B.free-leading t (suc s)))
               (g : (t : ℕ) (b : t ≤ w) → AbGroupHom (In.C t b) (B.free-leading t s))
               (previous : (t : ℕ) (b : t ≤ w) (x : In.M t b .fst) →
                 B.differential t s .fst (f t b .fst x) ≡ g t b .fst (In.e t b .fst x)) where
      module Cell (j : Fin (EMCoordinates.count L.L)) where
        t : ℕ
        t = L.offset j
        b : t ≤ w
        b = L.within j
        x : In.A t b .fst
        x = Row.Generator.element j
        y : B.free-leading t (suc s) .fst
        y = f t b .fst (In.d t b .fst x)
        closed : B.differential t s .fst y ≡ AbGroupStr.0g (B.free-leading t s .snd)
        closed = previous t b (In.d t b .fst x) ∙ cong (g t b .fst) (In.squared t b x) ∙ IsGroupHom.pres1 (g t b .snd)
        preimage : B.free-leading t (suc (suc s)) .fst
        preimage = B.extra t (suc s) .fst y
        boundary : B.differential t (suc s) .fst preimage ≡ y
        boundary = B.lift-cycle t s y closed
      values : Row.Values
      values = Cell.preimage
      map : (t : ℕ) (b : t ≤ w) → AbGroupHom (In.A t b) (B.free-leading t (suc (suc s)))
      map t b = Row.By.extend values t b
      generator-square : (j : Fin (EMCoordinates.count L.L)) →
        B.differential (Cell.t j) (suc s) .fst (map (Cell.t j) (Cell.b j) .fst (Cell.x j)) ≡ Cell.y j
      generator-square j = cong (B.differential (Cell.t j) (suc s) .fst) (Row.Generator.computes j values) ∙ Cell.boundary j
