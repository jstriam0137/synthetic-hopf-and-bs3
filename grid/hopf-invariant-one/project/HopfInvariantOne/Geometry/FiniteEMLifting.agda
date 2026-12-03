{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMLifting where

-- The actual finite lifting step used in a comparison of EM fiber towers.
-- Zero reduced cohomology classes yield merely existing pointed
-- nullhomotopies, and finite choice remains under propositional truncation.
-- The resulting lift has a full pointed commuting square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.FinSet.FiniteChoice as Finite
import Cubical.Data.SumFin.Properties as SumFin
open import HopfInvariantOne.Geometry.CofiberCounit using (nullhomotopy-at-basepoint)
open import HopfInvariantOne.Geometry.FiniteEMTower

private
  variable
    ℓ : Level

module PointedLift {X Y P : Pointed ℓ} (q : Y →∙ P) (f : X →∙ Y)
  (null : q ∘∙ f ≡ const∙ X P) where

  private
    at-base : (λ i → null i .fst (pt X))
      ≡ cong (q .fst) (f .snd) ∙ q .snd
    at-base = nullhomotopy-at-basepoint (q ∘∙ f) null

    base-adjust : Path (typ (fiber∙ q))
      (f .fst (pt X) , (λ i → null i .fst (pt X)))
      (f .fst (pt X) , cong (q .fst) (f .snd) ∙ q .snd)
    base-adjust i = f .fst (pt X) , at-base i

    base-follow : Path (typ (fiber∙ q))
      (f .fst (pt X) , cong (q .fst) (f .snd) ∙ q .snd)
      (pt (fiber∙ q))
    base-follow i = f .snd i , compPath-filler' (cong (q .fst) (f .snd)) (q .snd) (~ i)

  pointed-lift : X →∙ fiber∙ q
  pointed-lift .fst x = f .fst x , (λ i → null i .fst x)
  pointed-lift .snd = base-adjust ∙ base-follow

  projection : fiber∙ q →∙ Y
  projection = fst , refl

  lift-square : projection ∘∙ pointed-lift ≡ f
  lift-square = ΣPathP (refl ,
    sym (rUnit (cong fst (base-adjust ∙ base-follow)))
    ∙ cong-∙ fst base-adjust base-follow
    ∙ sym (lUnit (f .snd)))

  lift-null-value : (x : typ X)
    → pointed-lift .fst x .snd ≡ (λ i → null i .fst x)
  lift-null-value x = refl

-- This finite-choice theorem is derived from the pinned constructive
-- FinSet theorem.  It does not choose an element outside the truncation.
finite-choice : {n : ℕ} (T : Fin n → Type ℓ)
  → ((j : Fin n) → PT.∥ T j ∥₁) → PT.∥ ((j : Fin n) → T j) ∥₁
finite-choice {n = n} T = Finite.choice
  (Fin n , n , PT.∣ invEquiv (SumFin.SumFin≃Fin n) ∣₁) T

module Coordinates {X Y : Pointed₀} {L : EMCoordinates}
  (observations : Observations Y L) (f : X →∙ Y) where

  q = evaluation observations

  coordinate-null-type : Fin (EMCoordinates.count L) → Type₀
  coordinate-null-type j = observations j ∘∙ f
    ≡ const∙ X (EM∙ ℤ/2 (EMCoordinates.degree L j))

  assemble-null : ((j : Fin (EMCoordinates.count L)) → coordinate-null-type j)
    → q ∘∙ f ≡ const∙ X (EMProduct L)
  assemble-null nulls i .fst x j = nulls j i .fst x
  assemble-null nulls i .snd k j = nulls j i .snd k

  CoordinateZero : Type₀
  CoordinateZero = (j : Fin (EMCoordinates.count L))
    → ST.∣ observations j ∘∙ f ∣₂ ≡ 0ₕ∙ (EMCoordinates.degree L j)

  merely-null : CoordinateZero → PT.∥ q ∘∙ f ≡ const∙ X (EMProduct L) ∥₁
  merely-null zero-classes = PT.map assemble-null
    (finite-choice coordinate-null-type
      (λ j → Iso.fun ST.PathIdTrunc₀Iso (zero-classes j)))

  LiftData : Type₀
  LiftData = Σ[ lifted ∈ (X →∙ Stage.next observations) ]
    (Stage.projection observations ∘∙ lifted ≡ f)

  merely-lift : CoordinateZero → PT.∥ LiftData ∥₁
  merely-lift zero-classes = PT.map
    (λ null → PointedLift.pointed-lift q f null , PointedLift.lift-square q f null)
    (merely-null zero-classes)

-- This specializes to the exact inductive situation of audit B.3:
-- restrictions along a source tower stage kill the finitely many target
-- coordinate degrees.  The input is actual zero reduced classes, not an
-- assumed lift or an assumed commuting square.
module StageComparison {S Snext T : Pointed₀} {L : EMCoordinates}
  (source-step : Snext →∙ S) (target-observations : Observations T L)
  (u : S →∙ T) where

  RestrictionsZero : Type₀
  RestrictionsZero = (j : Fin (EMCoordinates.count L))
    (v : S →∙ EM∙ ℤ/2 (EMCoordinates.degree L j))
    → ST.∣ v ∘∙ source-step ∣₂ ≡ 0ₕ∙ (EMCoordinates.degree L j)

  module C = Coordinates target-observations (u ∘∙ source-step)

  coordinate-classes-zero : RestrictionsZero → C.CoordinateZero
  coordinate-classes-zero zero-restrictions j =
    cong ST.∣_∣₂ (sym (∘∙-assoc (target-observations j) u source-step))
    ∙ zero-restrictions j (target-observations j ∘∙ u)

  merely-comparison-step : RestrictionsZero → PT.∥ C.LiftData ∥₁
  merely-comparison-step zero-restrictions =
    C.merely-lift (coordinate-classes-zero zero-restrictions)
