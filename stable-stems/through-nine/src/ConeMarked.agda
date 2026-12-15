{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeMarked where

-- Fix the marked representatives used by the cone test. Only the lift
-- of ν₁₂ is a choice, and its existence uses the vanishing fourth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import StableStems.Vanishing using (fourth-stem)
open import HopfProducts using (module Suspensions)
import NuBar
open NuBar.Detection using (module E; module W)
import CayleyDicksonPointedProjection as Hopf
import StemThree.SphereThomSqFour as Thom
import Toda

private
  module N = Suspensions 3 Hopf.projection-pointed
  module Q = Hopf.Q.Hopf.Uniform
  module V = N.S.Square 4 4 ≤-refl (Thom.Family.witness Q.family Q.northChart Q.totalEquiv)

η₁₀ : S₊∙ 11 →∙ S₊∙ 10
η₁₀ = E.marked 7

ν₁₁ : S₊∙ 14 →∙ S₊∙ 11
ν₁₁ = N.marked 6

ν₁₂ : S₊∙ 15 →∙ S₊∙ 12
ν₁₂ = N.marked 7

ν₁₅ : S₊∙ 18 →∙ S₊∙ 15
ν₁₅ = N.marked 10

Cη₁₀ = cofib∙ (fst η₁₀)
q : Cη₁₀ →∙ S₊∙ 12
q = connecting∙ (fst η₁₀)

LiftType : Type₀
LiftType = Σ[ v ∈ (S₊∙ 15 →∙ Cη₁₀) ] q ∘∙ v ≡ ν₁₂

private
  module T = Toda.Triple (idfun∙ (S₊∙ 10)) η₁₀ ν₁₁

  abstract
    agrees : q ≡ T.projection
    agrees = ΣPathP (funExt same , refl)
      where
      same : (x : typ Cη₁₀) → fst q x ≡ fst T.projection x
      same (inl tt) = refl
      same (inr _) = refl
      same (push _ t) = refl

    coextend : T.Right → LiftType
    coextend p = T.coextension p , cong (_∘∙ T.coextension p) agrees ∙ T.lift p

abstract
  lifts : PT.∥ LiftType ∥₁
  lifts = PT.map coextend
    (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (fourth-stem 4) _ _))

-- The Steenrod detections persist under the pointed suspensions.
i : 2 ≤ 10
i = W.bound 8
j : 4 ≤ 12
j = V.bound 8
k : 4 ≤ 16
k = V.bound 12

abstract
  first : Witness Cη₁₀ 10 2 i
  first = subst (λ u → Witness (cofib∙ (fst u)) 10 2 i) (E.agrees 7) (W.persists 8)

  second : Witness (cofib∙ (fst ν₁₂)) 12 4 j
  second = subst (λ u → Witness (cofib∙ (fst u)) 12 4 j) (N.agrees 7) (V.persists 8)

  over : (v : S₊∙ 15 →∙ Cη₁₀) → q ∘∙ v ≡ ν₁₂ → Witness (cofib∙ (fst (q ∘∙ v))) 12 4 j
  over v p = subst (λ u → Witness (cofib∙ (fst u)) 12 4 j) (sym p) second

  third : Witness (cofib∙ (fst (suspMap 17 ν₁₅))) 16 4 k
  third = subst (λ u → Witness (cofib∙ (fst u)) 16 4 k) (N.agrees 11) (V.persists 12)
