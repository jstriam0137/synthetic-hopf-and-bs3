{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowFirstStage for the seventh stem.
module StemSeven.HighFirstStage where

-- Literal small EM observation stage, using the checked realization API.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (injSuc; snotz)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.Foundations.Pointed using (_∘∙_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import StemSeven.HighObservationExpressions as W

module I = Sphere.Initial 19
u : coHomRed 20 ℤ/2 I.C.Cofiber
u = ST.∣ I.coordinate ∘∙ I.S.layer-evaluation ∣₂
degree : Fin 4 → ℕ
degree = EM.EMCoordinates.degree W.first
boundary : (j : Fin 4) → coHomRed (suc (degree j)) ℤ/2 I.C.Cofiber
boundary j = Sq.SqRed⁺ 20 (suc (W.offset (j .fst))) u

private
  unequal : (j : Fin 4) → ¬ (suc (degree j) ≡ 20)
  unequal (0 , _) p = <→≢ (0 , refl) (sym p)
  unequal (1 , _) p = <→≢ (1 , refl) (sym p)
  unequal (2 , _) p = <→≢ (3 , refl) (sym p)
  unequal (suc (suc (suc _)) , _) p = <→≢ (7 , refl) (sym p)

abstract
  cycles : (j : Fin 4) → coHomFun∙ (suc (degree j)) I.C.quotient (boundary j) ≡ 0ₕ∙ (suc (degree j))
  cycles j = I.other-degree (degree j) (unequal j) _

module Stage = Real.RealizedExpressions I.S.projection W.first boundary cycles
abstract
  exists : PT.∥ Stage.R.RealizationData ∥₁
  exists = Stage.R.merely-realize
