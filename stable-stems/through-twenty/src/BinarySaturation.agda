{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinarySaturation where

-- A uniform upper bound for every subgroup of 2-power torsion
-- is a bound for their union: a finite list has a common exponent.
-- A family of the maximal size therefore enumerates the union.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice; Labels)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import ReadPrimary using (Primary)
open import ThreeByThree using (Period)
open import FiniteKernelLift using (Family)
open import KernelLabels using (widen)
open import FiniteUpper using (large)
open import BinaryBounds using (Upper)
open import DyadicScale using (doubles)
open import BinaryAscent using (Lower)

Part : Group₀ → Type₀
Part G = Σ[ x ∈ fst G ] Primary G x

Size : ℕ → Group₀ → Type₀
Size m G = T.∥ Fin m ≃ Part G ∥₁

module At {G : Group₀} (c : Comm G) (m : ℕ) where
  private module A (r : ℕ) = Torsion G c (2 ^ r)
  abstract
    bound : Upper {G} m c → Bound m (Part G)
    bound b l f = T.rec T.squash₁ assign (finite-choice {l = l} {P = λ i → Σ[ k ∈ ℕ ] Period (2 ^ k) G (fst (f i))} each)
      where
      each : (i : Fin l) → T.∥ (Σ[ k ∈ ℕ ] Period (2 ^ k) G (fst (f i))) ∥₁
      each i = T.map (λ { (k , p) → k , sym (doubles G k _) ∙ p }) (snd (f i))
      assign : ((i : Fin l) → (Σ[ k ∈ ℕ ] Period (2 ^ k) G (fst (f i)))) → T.∥ Labels m f ∥₁
      assign e = T.map (λ { (v , t) → v , λ i j p → Σ≡Prop (λ _ → T.squash₁)
        (cong fst (t i j p)) }) (b r l list)
        where
        u : Σ[ k ∈ ℕ ] ((i : Fin l) → fst (e i) ≤ k)
        u = large l (λ i → fst (e i))
        r : ℕ
        r = fst u
        list : Fin l → fst (A.group r)
        list i = fst (f i) , widen G (fst (e i)) r (snd u i) _ (snd (e i))

    family : Lower {G} m c → T.∥ Family m (Part G) ∥₁
    family = T.map λ { (r , v , t) →
      (λ i → fst (v i) , T.∣ r , doubles G r _ ∙ snd (v i) ∣₁) ,
      λ p → t (kerGroup≡ (A.scale r) (cong fst p)) }

    size : Upper {G} m c → Lower {G} m c → Size m G
    size b low = T.map (λ { (v , t) → v , finite-equivalence
      (isSetΣ (GroupStr.is-set (snd G)) (λ _ → isProp→isSet T.squash₁))
      (bound b) v t }) (family low)
