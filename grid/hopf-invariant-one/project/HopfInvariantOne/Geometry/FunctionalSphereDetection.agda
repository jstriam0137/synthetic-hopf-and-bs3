{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FunctionalSphereDetection where

-- Positive Sq^i on a two-cell cofiber is detected by a cohomology
-- class on the ACTUAL first EM fiber. Its pullback along a pointed
-- lift of the attaching map is nonzero, in degree N+i-1.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM; Iso-EM-ΩEM+1-gen)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHomFun; 0ₕ; 0ₕ∙)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (SqRed)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (Sq∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.CofiberBottomGenerator as Bottom
import HopfInvariantOne.Geometry.FunctionalCofiberOperation as Operation
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.FunctionalEMDetection as Generic

module Sphere (k a j : ℕ) (above : 2 + k ≤ suc a) (allowed : suc j ≤ 2 + k)
  (f : S₊∙ (suc a) →∙ S₊∙ (2 + k)) where
  module B = Bottom.Sphere k
  module I = B.P.I
  A = S₊∙ (suc a)
  X = S₊∙ (2 + k)
  N = 2 + k
  d = suc (j + suc k)
  F = I.S.next
  C = cofib∙ (f .fst)
  θ = Sq∙ N (suc j) allowed
  private
    off : ¬ (suc d ≡ N)
    off p = <-irrefl (subst (N <_) p (j , solveℕ!))
  module GenericCase = Generic.Sphere k a d above off θ f
  open GenericCase public using (module Representative; LiftData; Result)

  private
    Motive : coHomRed N ℤ/2 C → Type₀
    Motive x = ¬ (SqRed N (suc j) allowed x ≡ 0ₕ∙ (suc d)) → PT.∥ Result ∥₁

  detects : Witness C N (suc j) allowed → PT.∥ Result ∥₁
  detects (x , nz) = ST.elim {B = Motive} (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
    (λ z → Representative.detection z) x nz
