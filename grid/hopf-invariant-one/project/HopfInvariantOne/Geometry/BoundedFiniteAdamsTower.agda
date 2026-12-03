{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedFiniteAdamsTower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum using (inr)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isContr→isFinSet)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsFreeStep as Step

module Window (base w : ℕ) (room : w ≤ base) where
  a : ℕ → ℕ
  a h = suc (h + base)
  Connected : ℕ → Pointed₀ → Type₀
  Connected h X = isConnected (suc (a h)) (typ X)
  Finite : ℕ → Pointed₀ → Type₀
  Finite h X = Step.FiniteWindow (a h) w X
  module Next (h : ℕ) (X : Pointed₀) (c : Connected (suc h) X) (f : Finite (suc h) X) =
    Step.At (h + base) w (≤-trans room (≤SumRight {n = base} {k = h})) X c f using (module O; module Chosen)
  Tower : (h : ℕ) (X : Pointed₀) (c : Connected h X) (f : Finite h X) → Type₀
  Tower zero X c f = Unit
  Tower (suc h) X c f = Σ[ choice ∈ Next.O.Selection h X c f ]
    Tower h (Next.Chosen.S.next h X c f choice) (Next.Chosen.next-connected h X c f choice) (Next.Chosen.next-finite h X c f choice)
  abstract
    construct : (h : ℕ) (X : Pointed₀) (c : Connected h X) (f : Finite h X) → PT.∥ Tower h X c f ∥₁
    construct zero X c f = PT.∣ tt ∣₁
    construct (suc h) X c f = PT.rec PT.squash₁ (λ pick → PT.map (pick ,_)
      (construct h (Next.Chosen.S.next h X c f pick) (Next.Chosen.next-connected h X c f pick) (Next.Chosen.next-finite h X c f pick)))
      (Next.O.choose h X c f)
  private
    sphere-positive : (n d : ℕ) → isFinSet (coHomRed (suc d) ℤ/2 (S₊∙ (suc n)))
    sphere-positive n d with discreteℕ (suc d) (suc n)
    ... | yes p = EquivPresIsFinSet (coHom≅coHomRed d ℤ/2 (S₊∙ (suc n)) .fst)
      (EquivPresIsFinSet (invEquiv (Hⁿ[Sᵐ,G]Full ℤ/2 (suc d) n .fst (inr p) .fst)) (Step.AtDegree 2))
    ... | no p = isContr→isFinSet (0ₕ∙ (suc d) , λ x → sym (Sphere.Initial.other-degree n d p x))
  sphere-finite : (h : ℕ) → Finite h (S₊∙ (a h))
  sphere-finite h r _ = sphere-positive (h + base) ((h + base) + r)
  sphere : (h : ℕ) → PT.∥ Tower h (S₊∙ (a h)) (sphereConnected (a h)) (sphere-finite h) ∥₁
  sphere h = construct h (S₊∙ (a h)) (sphereConnected (a h)) (sphere-finite h)
