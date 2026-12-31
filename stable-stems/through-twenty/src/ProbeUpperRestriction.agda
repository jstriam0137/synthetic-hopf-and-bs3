{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeUpperRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- Evaluate the corrected rows on each high loop.
open import StableProfiles using (P2; P3; R3)
open import AdamsStage using (Spots; module State)
import ProbeUpperIncidence as Axis
import PartialFifthStage
import TwentyRelativeDomain
import TwentyRelativeStage as Stage

module Over (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (v : Stage.At.Realization false X o ready presented) where
  module C = TwentyRelativeDomain.On false X o using (next; module F)
  module V = Stage.At.W false X o ready presented using (module R)
  module S = PartialFifthStage.Along C.next (λ i → fst (v i))
    using (next; q; projection; module At-map; module Given; ι; square)
  a₀ = ∣ fst (v (0 , tt)) ∣₂
  a₁ = ∣ fst (v (1 , tt)) ∣₂
  a₂ = ∣ fst (v (2 , tt)) ∣₂
  a₃ = ∣ fst (v (3 , tt)) ∣₂
  a₄ = ∣ fst (v (4 , tt)) ∣₂
  a₅ = ∣ fst (v (5 , tt)) ∣₂

  module Full (Y : Pointed₀) (a : Y →∙ K 62) (b : Y →∙ K 60)
      (c : Y →∙ K 62) (d : Y →∙ K 63) (a₉ : Y →∙ K 63) where
    module A = Axis.Full Y a b c d a₉ using (v; module Along)
    module J = A.Along C.F.q using (j; Incident; read₀; read₁; read₂; read₃; read₄; read₅)
    open J public using (j)
    private
      abstract
        r₀ : J.Incident 4 0 a₀
        r₀ = cong (V.R.High.pull 46 (37 , refl)) (sym (snd (v (0 , tt))))
          ∙ V.R.boundary 46 (37 , refl) a₀
        r₁ : J.Incident 11 1 a₁
        r₁ = cong (V.R.High.pull 53 (30 , refl)) (sym (snd (v (1 , tt))))
          ∙ V.R.boundary 53 (30 , refl) a₁
        r₂ : J.Incident 13 2 a₂
        r₂ = cong (V.R.High.pull 55 (28 , refl)) (sym (snd (v (2 , tt))))
          ∙ V.R.boundary 55 (28 , refl) a₂
        r₃ : J.Incident 18 3 a₃
        r₃ = cong (V.R.High.pull 60 (23 , refl)) (sym (snd (v (3 , tt))))
          ∙ V.R.boundary 60 (23 , refl) a₃
        r₄ : J.Incident 19 4 a₄
        r₄ = cong (V.R.High.pull 61 (22 , refl)) (sym (snd (v (4 , tt))))
          ∙ V.R.boundary 61 (22 , refl) a₄
        r₅ : J.Incident 21 5 a₅
        r₅ = cong (V.R.High.pull 63 (20 , refl)) (sym (snd (v (5 , tt))))
          ∙ V.R.boundary 63 (20 , refl) a₅

    abstract
      fourth : coHomFun∙ 61 j a₄ ≡ SqRed⁺ 60 1 ∣ b ∣₂
      fourth = J.read₄ a₄ r₄
      fifth : coHomFun∙ 63 j a₅ ≡ SqRed⁺ 62 1 ∣ a ∣₂
      fifth = J.read₅ a₅ r₅
      raised : SqRed⁺ 62 1 ∣ a ∣₂ ≡ 0ₕ∙ 63 → T.∥ S.At-map.Result Y j ∥₁
      raised h = S.At-map.obtain Y j
        (J.read₀ a₀ r₀ , J.read₁ a₁ r₁ , J.read₂ a₂ r₂ , J.read₃ a₃ r₃ , fifth ∙ h)

  module On (Y : Pointed₀) (a : Y →∙ K 62) (b : Y →∙ K 60)
      (c : Y →∙ K 62) (d : Y →∙ K 63) =
    Full Y a b c d (const∙ _ _)
