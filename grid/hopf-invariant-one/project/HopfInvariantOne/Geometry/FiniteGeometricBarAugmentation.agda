{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteGeometricBarAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; znots)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Sum
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Sphere
import HopfInvariantOne.Geometry.FiniteZeroGradeAgreement as Zero

module Window (base w : ℕ) (room : w ≤ base) where
  private
    module T = Stages.Window base w room using (Tower; Layer)
    module A = Build.Window base w room using (a)
  module At (h : ℕ) (tower : T.Tower (2 + h) (S₊∙ (A.a (2 + h)))) (range : G.Cutoffs) where
    private
      module First = T.Layer (tower .fst) using (module S)
      module Second = T.Layer (tower .snd .fst) using (module S; a)
      module Head = Ext.Window.Row base w room (tower .fst) range 0 using (Values; module L; module By; module Generator)
      module Next = Ext.Window.Row base w room (tower .snd .fst) range 1 using (Values; module L; module By; module Generator)
      module Grade = Sphere.At range ((2 + h) + base) using (target; equivalence)
      module B (r : ℕ) = Bar.In range r using (B; free-leading; differential; augmentation; section; covers; extra; lift-bottom)
      module W (r : ℕ) = G.In.At range 0 r using (module P)
      module R (r : ℕ) (b : r ≤ w) = Exact.Window.Row base w room (tower .fst) r b using (d; module E)
      module D (r : ℕ) = Complex.Differential Second.S.projection First.S.projection ℤ/2 (Second.a + r) using (differential; augmentation-zero; module F; module Q)
      to-bar : (r : ℕ) → AbGroupHom (Grade.target r) (B.B r 0)
      to-bar = λ r → GroupEquiv→GroupHom (invGroupEquiv (Grade.equivalence r))
    module Homogeneous (r : ℕ) (b : r ≤ w) where
      H = coHomRedGr (R.d r b) ℤ/2 (D.Q.Cofiber r)
      augmentation : AbGroupHom H (B.B r 0)
      augmentation = compGroupHom (R.E.quotient-pullback r b) (to-bar r)
    private
      values : Head.Values
      values j = B.section r .fst (Homogeneous.augmentation r (Head.L.within j) .fst (Head.Generator.element j))
        where r = Head.L.offset j
    head : (r : ℕ) (b : r ≤ w) → AbGroupHom (Homogeneous.H r b) (B.free-leading r 0)
    head r b = Head.By.extend values r b
    private
      off : (r : ℕ) → isProp (B.B (suc r) 0 .fst)
      off r = isContr→isProp (Sum.Construction.empty-support (W.P.Profile (suc r)) Scalars (λ q → znots (q .snd)))
      module Z = Zero.Window.Row.Into base w room (tower .fst) (λ r → B.B r 0) off using (Map; module Pair)
      left : Z.Map
      left r b = compGroupHom (head r b) (B.augmentation r)
      gen : (j : Fin (EMCoordinates.count Head.L.L)) → let r = Head.L.offset j ; b = Head.L.within j ; x = Head.Generator.element j in
        left r b .fst x ≡ Homogeneous.augmentation r b .fst x
      gen j = cong (B.augmentation (Head.L.offset j) .fst) (Head.Generator.computes j values) ∙ B.covers (Head.L.offset j) _
    square : (r : ℕ) (b : r ≤ w) (x : Homogeneous.H r b .fst) → B.augmentation r .fst (head r b .fst x) ≡ Homogeneous.augmentation r b .fst x
    square = Z.Pair.agrees left Homogeneous.augmentation gen
    module Cell (j : Fin (EMCoordinates.count Next.L.L)) where
      r = Next.L.offset j
      b = Next.L.within j
      x = Next.Generator.element j
      y = head r b .fst (D.differential r .fst x)
      closed : B.augmentation r .fst y ≡ AbGroupStr.0g (B.B r 0 .snd)
      closed = square r b (D.differential r .fst x) ∙ cong (to-bar r .fst) (D.augmentation-zero r x) ∙ IsGroupHom.pres1 (to-bar r .snd)
      preimage = B.extra r 0 .fst y
    next : (r : ℕ) (b : r ≤ w) → AbGroupHom (coHomRedGr (Second.a + r) ℤ/2 (D.F.Cofiber r)) (B.free-leading r 1)
    next r b = Next.By.extend Cell.preimage r b
    on-generator : (j : Fin (EMCoordinates.count Next.L.L)) → B.differential (Cell.r j) 0 .fst (next (Cell.r j) (Cell.b j) .fst (Cell.x j)) ≡ Cell.y j
    on-generator j = cong (B.differential (Cell.r j) 0 .fst) (Next.Generator.computes j Cell.preimage)
      ∙ B.lift-bottom (Cell.r j) (Cell.y j) (Cell.closed j)
