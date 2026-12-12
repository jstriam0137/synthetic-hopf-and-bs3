{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowSecondCycles for the seventh stem.
module StemSeven.HighSecondCycles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import StemSeven.HighObservationExpressions as W
import StemSeven.HighFirstStage as First
import Cubical.HITs.PropositionalTruncation as PT
import StemSeven.HighRelationClosure as Closure

module At (r : First.Stage.R.RealizationData) where
  module G = First.Stage.R.Chosen r
  module F = First.I
  module D = First.Stage.Chosen r using (differential-on-expression)
  module E = Closure.At F.C.Cofiber First.u
  cohom : Gr.SquareGroups
  cohom = Real.CohomologySquares G.C.Cofiber
  degree : Fin 4 → ℕ
  degree = EM.EMCoordinates.degree W.second
  boundary : (j : Fin 4) → coHomRed (suc (degree j)) ℤ/2 G.C.Cofiber
  boundary j = W.E.evaluate cohom G.layer-generator (W.relation j)
  private
    abstract
      closes : (j : Fin 4) → W.E.evaluate (Gr.shift (Real.CohomologySquares F.C.Cofiber)) First.boundary (W.relation j) ≡ 0ₕ∙ (suc (suc (degree j)))
      closes (0 , _) = E.closes2
      closes (1 , _) = E.closes4
      closes (2 , _) = E.closes5
      closes (suc (suc (suc _)) , _) = E.closes9
  private
    unequal : (j : Fin 4) → ¬ (suc (degree j) ≡ 20)
    unequal (0 , _) p = <→≢ (0 , refl) (sym p)
    unequal (1 , _) p = <→≢ (2 , refl) (sym p)
    unequal (2 , _) p = <→≢ (3 , refl) (sym p)
    unequal (suc (suc (suc _)) , _) p = <→≢ (7 , refl) (sym p)
    abstract
      sphere-restriction-zero : (j : Fin 4) (x : coHomRed (suc (degree j)) ℤ/2 (S₊∙ 20))
        → coHomFun∙ (suc (degree j)) F.S.projection x ≡ 0ₕ∙ (suc (degree j))
      sphere-restriction-zero j x = cong (coHomFun∙ (suc (degree j)) F.S.projection)
        (F.other-degree (degree j) (unequal j) x)
        ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} (suc (degree j)) F.S.projection .snd)
  abstract
    layer-closes : (j : Fin 4)
      → LES.Sequence.connecting F.S.projection ℤ/2 (suc (degree j)) .fst
          (coHomFun∙ (suc (degree j)) G.C.quotient (boundary j))
        ≡ 0ₕ∙ (suc (suc (degree j)))
    layer-closes j = D.differential-on-expression (W.relation j) ∙ closes j

    cycles : (j : Fin 4) → coHomFun∙ (suc (degree j)) G.C.quotient (boundary j) ≡ 0ₕ∙ (suc (degree j))
    cycles j = LES.Sequence.connecting-injective-if-restriction-zero
      {A = F.S.next} {B = S₊∙ 20} F.S.projection ℤ/2 (suc (degree j))
      (sphere-restriction-zero j)
      (coHomFun∙ (suc (degree j)) G.C.quotient (boundary j)) (layer-closes j)
