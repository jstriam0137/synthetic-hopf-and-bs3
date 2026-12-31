{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeFirstMonomial where

-- Select integral lifts of A³B and its fourth square simultaneously.
-- Cartan supplies a lift before suspension and reduction commutes through all 39 suspensions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import TowerProbeBase using (B; module I; u; module L)
import SphereReductionDomain
import IntegralCartan
import PointwiseEven
import SuspendedReduction
import ProjectiveOverlap
open ST using (∣_∣₂)

private module First = SphereReductionDomain.At 46 using (Z; s)
private module Second = SphereReductionDomain.At 50 using (Z; s)
X = L.U 39
c = fst (L.up 39 8) ∣ u ∣₂
Pairing = Σ[ a ∈ (X →∙ First.Z) ] Σ[ b ∈ (X →∙ Second.Z) ]
  (∣ First.s ∘∙ a ∣₂ ≡ c) × (∣ Second.s ∘∙ b ∣₂ ≡ SqRed⁺ 47 4 c)

private
  module A = IntegralCartan.On B
  module J = SphereReductionDomain.At 7 using (Z; s)
  module M = SphereReductionDomain.At 11 using (Z; s)
  l b : B →∙ I.Z
  l = fst , refl
  b = snd , refl

  abstract
    gap : (f : B →∙ I.Z) → A.SqH⁺ 2 1 (A.Red 0 f) ≡ 0ₕ 3
    gap f = T.rec (ST.squash₂ _ _) (λ h → cong ∣_∣₂ (cong fst h))
      (ProjectiveOverlap.clear 0 1 _ (isConnectedEM 3) (hLevelEM ℤ/2 3) (Sq⁺∙ 2 1 ∘∙ (I.s ∘∙ f)))

  module U = A.By l (gap l) using (step; u)
  module V = A.By b (gap b) using (single; u)
  bracket : A.cupH⁺ 2 6 U.u (A.cupH⁺ 2 4 U.u (A.cupH⁺ 2 2 U.u V.u)) ≡ ∣ fst u ∣₂
  bracket = cong (A.cupH⁺ 2 6 U.u) (A.combine 2 U.u U.u 2 V.u)
    ∙ A.combine 4 U.u (A.cupH⁺ 2 2 U.u U.u) 2 V.u

  abstract
    monomial : A.Represents 6 ∣ fst u ∣₂
    monomial = A.change bracket (A.times l 4 (A.times l 2 (A.times l 0 (b , refl , λ x → PointwiseEven.integral (snd x)))))

    fourth : A.Represents 10 (A.SqH⁺ 8 4 ∣ fst u ∣₂)
    fourth = A.change (cong (A.SqH⁺ 8 4) bracket)
      (U.step 4 _ (U.step 2 _ (U.step 0 V.u V.single)) 4)

  z : B →∙ J.Z
  z = fst monomial
  w : B →∙ M.Z
  w = fst fourth
  module S = SuspendedReduction.From B 8 (6 , refl) z using (agrees; raise)
  module D = SuspendedReduction.From B 12 (10 , refl) w using (agrees; raise)

  abstract
    bottom : ∣ J.s ∘∙ z ∣₂ ≡ ∣ u ∣₂
    bottom = T.rec (ST.squash₂ _ _)
      (λ h → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 8) h))
      (Iso.fun ST.PathIdTrunc₀Iso (fst (snd monomial)))

    upper : ∣ M.s ∘∙ w ∣₂ ≡ SqRed⁺ 8 4 ∣ u ∣₂
    upper = T.rec (ST.squash₂ _ _)
      (λ h → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 12) h))
      (Iso.fun ST.PathIdTrunc₀Iso (fst (snd fourth)))

    shifted : fst (L.up 39 12) (SqRed⁺ 8 4 ∣ u ∣₂) ≡ SqRed⁺ 47 4 c
    shifted = L.A.R.faithful 39 51 _ _ (L.reads-word 39 8 ∣ u ∣₂ (4 ∷ [])
      ∙ sym (L.A.R.word-agrees 39 47 (4 ∷ []) c))

abstract
  pair : Pairing
  pair = S.raise 39 , D.raise 39 ,
    (S.agrees 39 ∙ L.agrees 39 8 ∣ J.s ∘∙ z ∣₂ ∙ cong (fst (L.up 39 8)) bottom) ,
    (D.agrees 39 ∙ L.agrees 39 12 ∣ M.s ∘∙ w ∣₂ ∙ cong (fst (L.up 39 12)) upper ∙ shifted)
