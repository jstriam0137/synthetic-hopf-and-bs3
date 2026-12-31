{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeReferenceLabel where

-- Every normalized probe admits a reading for each fifth operation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I)
open import TwentyRelativeDomain using () renaming (module I to Top)
open import StableProfiles using (P3; P2; R3)
open import AdamsStage using (Spots; module State)
import MarkedPartialLift
import ProbePlusMeasurements
import TwentyRelativeStage as Stage
open import ThreeCellNormalized using (D)
open import ThreeCellLines using (third)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import ProbeMeasuredLine using (module L)
import ProbeMeasuredLine
import PartialFifthOperation
import RelativeThirdCoordinate

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbePlusMeasurements.On c e using (U⁺; project; character; marked)

  module Over (X : Pointed₀) (o : Spots P3 42 X)
      (ready : State.Ready P3 42 X o 32)
      (presented : State.From.Presented P3 42 X o P2 R3 32)
      (r : Stage.At.Realization false X o ready presented) where
    private
      module M = MarkedPartialLift.Over.On X o ready presented r U⁺ character
        (coHomFun∙ 60 project C.augmented) (coHomFun∙ 63 project C.a) marked
        using (Result; module Along)
    module P = PartialFifthOperation.Over false X o ready presented r
      using (module A; Observation; Agreement; extend; next; projection)
    module V = ProbeMeasuredLine.Over c e using (χ; reads; second)
    module A = RelativeThirdCoordinate.Over false X o using (m; t)
    open V public using (χ)

    module Mark (b : M.Result) where
      j = fst b
      g = P.projection ∘∙ j

      abstract
        second : coHomFun∙ 62 g (SqRed⁺ 60 2 ∣ A.m ∣₂) ≡ 0ₕ∙ 62
        second = SqRed⁺-natural 60 2 g ∣ A.m ∣₂
          ∙ cong (SqRed⁺ 60 2) (fst (snd b)) ∙ V.second
        base : fst χ (coHomFun∙ 63 g ∣ A.t ∣₂) ≡ third
        base = cong (fst χ) (fst (snd (snd b))) ∙ V.reads
        bit : isInKer χ (coHomFun∙ 63 g (SqRed⁺ 61 2 ∣ fst (r (4 , tt)) ∣₂))
        bit = cong (L.scale third) (snd (snd (snd b)))

    module For (σ : P.A.Observation) where
      -- A witness includes the partial operation and a compatible
      -- reference. Only the resulting class will be used to select a root.
      Trial = (Σ[ z ∈ P.Observation ] P.Agreement σ z) × M.Result
      label : Trial → fst (H D 63)
      label ((z , _) , j , _) = fst χ (coHomFun∙ 63 j (fst z))

      abstract
        obtain : T.∥ M.Result ∥₁ → T.∥ Trial ∥₁
        obtain = T.map2 _,_ (P.extend σ)

      module With (b : Trial) = Mark (snd b)
