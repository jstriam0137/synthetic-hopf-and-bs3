{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianStaircaseCellChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙)
import HopfInvariantOne.Geometry.NaturalSmashTotalLeftBoundary as Cell
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.AcyclicCellChart as Assemble
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart
import HopfInvariantOne.Continuation.CartesianNativeCohomology as Native

module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) where
  module N = Native.At f g
  module X = Cart.At (f .fst) (g .fst)
  private module L = Cell.At f g
  Cell = L.J.R.Itr
  vertex : X.X.total →∙ Cell
  vertex = L.C₀.induced ∘∙ N.N.comparison

  private module Build = Assemble.Across N.N.comparison L.C₀.induced L.J.single-factors L.J.equivalence L.represents-collapse

  module With (G : AbGroup ℓ-zero) (d : ℕ) where
    private module M = Build.With G d (N.With.iso G d)
    open M public using (read)
    open M.Coordinates X.equivalence public using (chart; reads)
