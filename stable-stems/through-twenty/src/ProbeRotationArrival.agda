{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationArrival where

-- The path to the normalized comparison is induced by a change
-- upstairs. No new nullhomotopy of the fourth-stage row is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (K; coordinates)
open import ProbeRotationColumns using (M)
open import ProbeHighResidual using (Tail)
import ProbeTailRotation
import MarkedLowStage
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import AdamsTerms using (H)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import ProbeRotationColumns using (entry; value)
open import ProbeComparisonProduct using (below; _∧c_)
import ProbeRotationLift
import ProbeRotationAction
open IsGroupHom

private
  abstract
    connected : isConnected 48 (typ M)
    connected = isConnectedSubtr 48 5 (isConnectedEM 52) ∧c
      (isConnectedSubtr 48 6 (isConnectedEM 53) ∧c isConnectedSubtr 48 7 (isConnectedEM 54))

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)
  open ProbeTailRotation.Over X o using (b; module At)
  private module A = ProbeRotationAction.Over X o using (module On; action; rotate)
  module Change {U : Pointed₀} (g : U →∙ C.next) (m : U →∙ M) where
    module Step = A.On g m using (module Given; shift)
    open Step public using (shift)

    module Preserves (c : isConnected 42 (typ U))
        (first : coHomFun∙ 53 m (SqRed⁺ 52 1 ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53)
        (second : coHomFun∙ 55 m (SqRed⁺ 53 2 ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55)
        (third : coHomFun∙ 60 m value ≡ 0ₕ∙ 60) where
      private
        module G (n : ℕ) = AbGroupStr (snd (H U n))
        abstract
          same : (n : ℕ) → 2 Cubical.Data.Nat.+ n ≤ 82 →
            (z : C.next →∙ K n) (x : fst (H M n)) → ∣ z ∘∙ b ∣₂ ≡ x →
            coHomFun∙ n m x ≡ 0ₕ∙ n → ∣ z ∘∙ shift ∣₂ ≡ ∣ z ∘∙ g ∣₂
          same n h z x e s = Step.Given.formula c n h ∣ z ∣₂
            ∙ cong (G._+_ n ∣ z ∘∙ g ∣₂) (cong (coHomFun∙ n m) e ∙ s) ∙ G.+IdR n _

      abstract
        row₀ : (z : C.next →∙ K 46) → ∣ z ∘∙ shift ∣₂ ≡ ∣ z ∘∙ g ∣₂
        row₀ z = same 46 (34 , refl) z (0ₕ∙ 46) (below M 46 connected ∣ z ∘∙ b ∣₂)
          (pres1 (snd (coHomHom∙ {G = ℤ/2} 46 m)))
        row₁ : (z : C.next →∙ K 53) → ∣ z ∘∙ b ∣₂ ≡ SqRed⁺ 52 1 ∣ entry 2 ∣₂ →
          ∣ z ∘∙ shift ∣₂ ≡ ∣ z ∘∙ g ∣₂
        row₁ z e = same 53 (27 , refl) z _ e first
        row₂ : (z : C.next →∙ K 55) → ∣ z ∘∙ b ∣₂ ≡ SqRed⁺ 53 2 ∣ entry 3 ∣₂ →
          ∣ z ∘∙ shift ∣₂ ≡ ∣ z ∘∙ g ∣₂
        row₂ z e = same 55 (25 , refl) z _ e second
        row₃ : (z : C.next →∙ K 60) → ∣ z ∘∙ b ∣₂ ≡ value →
          ∣ z ∘∙ shift ∣₂ ≡ ∣ z ∘∙ g ∣₂
        row₃ z e = same 60 (20 , refl) z value e third

    module For (β : Tail →∙ fiber∙ low) (cB : isConnected 3 (typ C.B))
      (cC : isConnected 3 (typ C.next)) (z : C.next →∙ K 60)
      (test : (g : S₊∙ 60 →∙ C.next) →
        ∣ C.projection ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ z ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂)
      {W : Pointed₀} (r : W →∙ U) (t : W →∙ Tail) where
      module R = At β cB cC z test
      module D = ProbeRotationLift.Over.For X o β cB cC z test (g ∘∙ r) t
        using (Aux; Compare; rotation)

      module Given (p : D.Compare) (a : D.Aux p) (v : W →∙ M)
        (eq : (w : typ W) → fst v w ≡ ProbeRotationAction.sum (D.rotation p w) (fst m (fst r w))) where
        abstract
          arrives : (w : typ W) → fst z (fst shift (fst r w)) ≡ fst z (fst b (fst v w))
          arrives w = cong (fst z) (cong (λ y → A.rotate y (fst m (fst r w))) (sym (snd data₀))
            ∙ A.action (R.R.σ s) (D.rotation p w) (fst m (fst r w))
            ∙ cong (λ n → R.R.ρ (s , n)) (sym (eq w))) ∙ R.collapse (fst a) s (fst v w)
            where
            data₀ : Σ[ d ∈ R.R.Z × typ M ] R.R.ρ d ≡ fst g (fst r w)
            data₀ = R.R.onto (fst g (fst r w)) (fst t w) (cong (λ h → fst h w) p)
            s : R.R.Z
            s = fst (fst data₀)
