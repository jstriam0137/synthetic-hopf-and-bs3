{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsStageSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΠ)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHom≅coHomRed)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as HF
import HopfInvariantOne.Geometry.StableEMLayerCoordinates as Coordinates
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
open import HopfInvariantOne.Geometry.FiniteAdamsFreeStep using (AtDegree)
import HopfInvariantOne.Algebra.FiniteCyclePreimages as Cycles

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room using (Layer; Tower)
  module At {h : ℕ} {X : Pointed₀} (x : T.Layer h X) (r : ℕ) (ok : r ≤ w) where
    private
      module A = T.Layer x using (L; obs; k; a; weak; minimum; simple; upper; stable; offset; degree)
      P = A.a + r
      module C = Coordinates.Layer A.obs (suc A.k) (suc A.k) (suc A.k) A.weak A.minimum A.minimum A.simple A.minimum using (layer; module In)
      module E = C.In ℤ/2 P (A.stable r ok) (A.upper r ok) using (equivalence)
      factor : (j : Fin (EMCoordinates.count A.L)) → isFinSet (coHomRed P ℤ/2 (EM∙ ℤ/2 (EMCoordinates.degree A.L j)))
      factor j = subst (λ a → isFinSet (coHomRed P ℤ/2 (EM∙ ℤ/2 a))) (A.degree j)
        (EquivPresIsFinSet (coHom≅coHomRed (suc A.k + r) ℤ/2 _ .fst) (HF.single (suc A.k + A.offset j) P))
    abstract
      finite : isFinSet (coHomRed P ℤ/2 C.layer)
      finite = EquivPresIsFinSet (E.equivalence .fst) (isFinSetΠ (_ , AtDegree _) (λ j → _ , factor j))
  module Triple {h : ℕ} {X : Pointed₀} (tower : T.Tower (3 + h) X) (r : ℕ) (inside : r ≤ w) where
    private
      module Q = Exact.Window.Triple.In base w room {h = h} {X = X} tower r inside using (module Q; kernel-to-image)
      module D = Q.Q.D using (module First; module Next)
      module S = Cycles.At D.First.differential D.Next.differential (At.finite (tower .snd .fst) r inside) (At.finite (tower .fst) r inside)
        using (Splitting; choose)
    Splitting = S.Splitting
    abstract
      choose : PT.∥ Splitting ∥₁
      choose = S.choose Q.kernel-to-image
