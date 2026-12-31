{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSpheresComplete where

-- Collect the exponent bounds on the boundary spheres in degree 32.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import StableStems.ClassicalLow using (first)
open import SecondStem using (second-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import MarkedSixth using (sixth-stem)
open import EighthClassification using (eighth-stem)
open import StemSeven.CircleExponents using (Exponent)
open import RimSpheres using (Bounds)
open import RimTriangle using (Power; based)
open import CofibrePowers using (projects)
import ChosenCharts
import RimProjection

private
  module A = ChosenCharts.All RimProjection.complete
  C = ℤGroup/ 2
  abstract
    bit : Exponent 2 C
    bit = ℤ/2-elim {A = λ i → pos 2 ℤ[ C ]· i ≡ GroupStr.1g (snd C)} refl refl

    at-sphere : (n k : ℕ) → Exponent k (π'Gr 31 (S₊∙ (ℕ.suc n))) → Power k (S₊ (ℕ.suc n))
    at-sphere n k = based k {X = S₊∙ (ℕ.suc n)} (isConnectedSubtr' n 2 (sphereConnected (ℕ.suc n)))

    push : {A B : Group₀} → GroupEquiv A B → Exponent 2 A → Exponent 2 B
    push {A} {B} e h x = let y = invEq (fst e) x in
      cong (pos 2 ℤ[ B ]·_) (sym (secEq (fst e) x))
      ∙ projects (GroupEquiv→GroupHom e) 2 h y

abstract
  bounds : Bounds
  Bounds.one bounds = at-sphere 30 2 (push (first 28) bit)
  Bounds.two bounds = at-sphere 29 2 (push (second-stem 26) bit)
  Bounds.four bounds = at-sphere 27 1 (λ _ → isContr→isProp (fourth-stem 22) _ _)
  Bounds.five bounds = at-sphere 26 1 (λ _ → isContr→isProp (fifth-stem 20) _ _)
  Bounds.six bounds = at-sphere 25 2 (push (sixth-stem 18) bit)
  Bounds.eight bounds = at-sphere 23 2 (push (eighth-stem 14) (λ { (v , t) → ≡-× (bit v) (bit t) }))
  Bounds.nine bounds = at-sphere 22 2 (push (A.nine 12)
    (λ { (u , v , t) → ≡-× (bit u) (≡-× (bit v) (bit t)) }))
