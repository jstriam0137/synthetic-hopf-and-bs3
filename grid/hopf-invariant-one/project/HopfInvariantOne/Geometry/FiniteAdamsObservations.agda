{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsObservations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
import HopfInvariantOne.Geometry.FiniteObservationExpressionKernel as Kernel

module At (X : Pointed₀) (J : Type₀) (a : J → ℕ) (finite : isFinSet J)
  (classes-finite : (i : J) → isFinSet (coHomRed (a i) ℤ/2 X)) where
  Indices = Σ J (λ i → coHomRed (a i) ℤ/2 X)
  indices-finite : isFinSet Indices
  indices-finite = isFinSetΣ (J , finite) (λ i → _ , classes-finite i)
  count = indices-finite .fst
  record Selection : Type₀ where
    field
      enumeration : Fin count ≃ Indices
    slot : Fin count → J
    slot j = enumeration .fst j .fst
    L : EMCoordinates
    L = record { count = count ; degree = λ j → a (slot j) }
    field
      observations : Observations X L
      represents : (j : Fin count) → ST.∣ observations j ∣₂ ≡ enumeration .fst j .snd
    module S = Stage observations using (next; projection)
    private
      module K = Kernel.At L observations using (kills; module E)
      Killed : Indices → Type₀
      Killed (i , x) = coHomFun∙ (a i) S.projection x ≡ 0ₕ∙ (a i)
      on-slot : (j : Fin count) → Killed (enumeration .fst j)
      on-slot j = sym (cong (coHomFun∙ (a (slot j)) S.projection) (represents j)) ∙ K.kills (K.E.generator j)
    kills : (i : J) (x : coHomRed (a i) ℤ/2 X) → coHomFun∙ (a i) S.projection x ≡ 0ₕ∙ (a i)
    kills i x = subst Killed (secEq enumeration (i , x)) (on-slot (invEq enumeration (i , x)))
  private
    represented : (d : ℕ) (x : coHomRed d ℤ/2 X) → PT.∥ Σ[ f ∈ (X →∙ EM∙ ℤ/2 d) ] ST.∣ f ∣₂ ≡ x ∥₁
    represented d = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ f → PT.∣ f , refl ∣₁)
    select : Indices ≃ Fin count → PT.∥ Selection ∥₁
    select e = PT.map (λ reps → record { enumeration = invEquiv e ; observations = λ j → reps j .fst ; represents = λ j → reps j .snd })
      (finite-choice (λ j → Σ[ f ∈ (X →∙ EM∙ ℤ/2 (a (invEq e j .fst))) ] ST.∣ f ∣₂ ≡ invEq e j .snd)
        (λ j → represented _ _))
  abstract
    choose : PT.∥ Selection ∥₁
    choose = PT.rec PT.squash₁ (λ e → select (compEquiv e (SumFin≃Fin count))) (indices-finite .snd)
