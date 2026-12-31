{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowTrackCover where

-- The first equation has a nonzero restriction to the projective
-- axis. Consequently both low tracks come from the original product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Data.Empty as Empty using ()
open import TowerProbeEquations using (target; module I; module C; module From)
open import ProbeTargetCover using (connected; h)
open import TowerProbe using (G)
open import TowerProbeFibres using (U₀; p)
open import TowerProbeRange using (source)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import ProbeHighRestriction using (iₚ)
open import ProbePlusComparison using (pull)
open import ProbeTargetWords using (s₈)
import ProbeEquationReadings
import TowerProbeLines
import ProbeLowTarget
import TowerProbeRange
import ProbePlusComparison
import ProbePlus
import StableFiberPullback
import SingleEMBasis

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open From c
  open ProbePlus.On c e using (project)
  private
    module A = StableFiberPullback.At 40 f source (isConnectedSubtr 43 13 connected) ℤ/2
    module F = Functor ℤ/2 63 using (compose; homotopy)
    module X = ProbeEquationReadings.On c e using (p8; module M)
    module V = ProbePlusComparison.On (c , e) using (module At)
    abstract
      point : coHomFun∙ 63 X.M.u s₈ ≡ 0ₕ∙ 63 → Empty.⊥
      point t = true≢false (sym TowerProbeLines.observe84
        ∙ cong (fst TowerProbeLines.χ) (sym X.p8 ∙ t) ∙ pres1 (snd TowerProbeLines.χ))

      live : coHomFun∙ 55 f ∣ h ∣₂ ≡ 0ₕ∙ 55 → Empty.⊥
      live t = point (F.homotopy X.M.u (f ∘∙ iₚ) (λ _ → refl) s₈ ∙ sym (F.compose iₚ f s₈)
        ∙ cong (coHomFun∙ 63 iₚ) (SqRed⁺-natural 55 8 f ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 8) t ∙ pres1 (snd (SqRed⁺Hom {A = U₀} 55 8)))
        ∙ pres1 (snd (pull 63 iₚ)))

      mono : isInjective (pull 55 f)
      mono x q = T.rec (ST.squash₂ _ _) (λ where
        (inl a) → a
        (inr b) → Empty.rec (live (cong (coHomFun∙ 55 f) (sym b) ∙ q))) (ProbeLowTarget.span x)

      compose : (d : ℕ) (b : 2 + d ≤ 62) → isSurjective (pull d p₀) → isSurjective (pull d to-G)
      compose d b cover x = T.map (λ { (v , t) → invEq E v ,
        sym (Functor.compose ℤ/2 d p₀ p (invEq E v)) ∙ cong (coHomFun∙ d p₀) (secEq E v) ∙ t }) (cover x)
        where
        E : fst (H G d) ≃ fst (H U₀ d)
        E = fst (TowerProbeRange.In.e d b)
  abstract
    onto45 : isSurjective (pull 45 project)
    onto45 = V.At.cover 45 15 refl (36 , refl) (compose 45 (15 , refl)
      (A.Range.low 45 (36 , refl) (isContr→isProp
        (SingleEMBasis.below target 46 (isConnectedSubtr 48 8 connected)))))
    onto54 : isSurjective (pull 54 project)
    onto54 = V.At.cover 54 6 refl (27 , refl) (compose 54 (6 , refl) (A.Range.onto 54 (27 , refl) mono))
