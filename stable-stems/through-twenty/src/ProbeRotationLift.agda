{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeRotationLift where

-- Apply the residual formula to an arbitrary source. Once its low
-- comparison is fixed up to component, the rotation and the pointed
-- equality to its observation are likewise fixed up to component.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂; rec)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (K; coordinates)
open import ProbeRotationColumns using (M)
open import ProbeHighResidual using (Tail)
import ProbeTailRotation
import MarkedLowStage

private
  abstract
    connected : isConnected 3 (typ M)
    connected = connected-sigma 3 (isConnectedSubtr 3 50 (isConnectedEM {G' = ℤ/2} 52))
      (λ _ → connected-sigma 3 (isConnectedSubtr 3 51 (isConnectedEM {G' = ℤ/2} 53))
        (λ _ → isConnectedSubtr 3 52 (isConnectedEM {G' = ℤ/2} 54)))

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)
  open ProbeTailRotation.Over X o using (b; module At)

  module For (β : Tail →∙ fiber∙ low) (cB : isConnected 3 (typ C.B))
    (cC : isConnected 3 (typ C.next)) (z : C.next →∙ K 60)
    (test : (g : S₊∙ 60 →∙ C.next) →
      ∣ C.projection ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ z ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂)
    {W : Pointed₀} (j : W →∙ C.next) (a : W →∙ Tail) where
    private module R = At β cB cC z test using (Choice; below; enough; formula; turn)

    Compare = cut ∘∙ j ≡ β ∘∙ a
    Result = Σ[ v ∈ (W →∙ M) ] z ∘∙ j ≡ z ∘∙ (b ∘∙ v)

    rotation : Compare → typ W → typ M
    rotation p y = R.turn (fst j y) (fst a y) (cong (λ h → fst h y) p)

    Aux : Compare → Type
    Aux p = R.Choice × (rotation p (pt W) ≡ pt M)

    abstract
      enough : (p : Compare) → isConnected 2 (Aux p)
      enough p = connected-sigma 2 R.enough (λ _ → isConnectedPath 2 connected _ _)

      exists : (p : Compare) → T.∥ Aux p ∥₁
      exists p = inhabited (isConnectedSubtr 1 1 (enough p))

    read : (p : Compare) → Aux p → Result
    read p u = (rotation p , snd u) , →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60)
      (funExt λ y → R.formula (fst u) (fst j y) (fst a y) (cong (λ h → fst h y) p))

    abstract
      fixed : (p : Compare) (u v : Aux p) → ∣ read p u ∣₂ ≡ ∣ read p v ∣₂
      fixed p u v = T.rec (squash₂ _ _) (cong (λ d → ∣ read p d ∣₂))
        (inhabited (isConnectedPath 1 (enough p) _ _))

    value : Compare → ∥ Result ∥₂
    value p = T.rec→Set squash₂ (λ d → ∣ read p d ∣₂) (fixed p) (exists p)

    component : ∥ Compare ∥₂ → ∥ Result ∥₂
    component = rec squash₂ value

    abstract
      agrees : (p : Compare) (u : Aux p) → value p ≡ ∣ read p u ∣₂
      agrees p u = cong (T.rec→Set squash₂ (λ d → ∣ read p d ∣₂) (fixed p))
        (T.squash₁ (exists p) T.∣ u ∣₁)

      below : (p : Compare) (u : Aux p) (n : ℕ) (f : C.next →∙ K n) (l : isOfHLevel 61 (typ (K n))) →
        f ∘∙ j ≡ f ∘∙ (b ∘∙ fst (read p u))
      below p u n f l = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n)
        (funExt λ y → R.below n f l (fst u) (fst j y) (fst a y) (cong (λ h → fst h y) p))
