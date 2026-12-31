{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCommonTrial where

-- Select a lift with both the fourth reading and the restriction
-- of the third nullhomotopy prescribed. Existence is propositional.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂)
open import ChosenProbe using (reads)
open import TowerProbeEquations using (module C)
import ProbeFourthAdjustment
import RelativeThirdCoordinate
import PartialFifthStage
import TwentyRelativeTranslation
import ProbeWideSelect
import MarkedPartialLift
import ProbeCommonBase
import BinaryAction

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)
  module B = ProbeCommonBase.Over tower using (Common)
  open B public using (Common)
  module X = RelativeThirdCoordinate.Over false X₃ o₃ using (m; t; reads)
  module Row (v : Realization) where
    module V = TwentyRelativeTranslation.Over false X₃ o₃ ready presented v
      using (Result; turn; realizes; module Result)
    module J = ProbeFourthAdjustment.Over.For X₃ o₃ ready presented v Reading.character
      using (reads; adjust; normalized)
    action : Bool → Y →∙ Y
    action = BinaryAction.apply V.turn

    abstract
      applied : (g : U⁺ →∙ Y) (b : Bool) → action b ∘∙ g ≡ J.adjust b g
      applied g false = ∘∙-idʳ g
      applied g true = refl

      third : (b : Bool) → ∣ fst (v (3 , tt)) ∘∙ action b ∣₂ ≡ ∣ fst (v (3 , tt)) ∣₂
      third false = cong ∣_∣₂ (∘∙-idˡ (fst (v (3 , tt))))
      third true = V.Result.row3 V.realizes

  module At (u : Common) where
    open ProbeCommonBase.Over.At tower u using (g; z)
    module Side (v : Realization) where
      module I = ProbeCommonBase.Over.At.Side tower u v using (module Selection; module For; module A; Full)
      module A = I.A
      module V = Row v
      bit : Bool
      bit = V.J.reads g
      f : Y →∙ Y
      f = V.action bit
      module Q = PartialFifthStage.Along.At-map Y (λ i → fst (v i)) U⁺ g using (Inputs)
      OK : Type
      OK = (∣ fst (v (3 , tt)) ∣₂ ≡ ∣ z ∣₂) ×
        (coHomFun∙ 60 g ∣ X.m ∣₂ ≡ coHomFun∙ 60 Reading.project C.augmented) ×
        (coHomFun∙ 63 g ∣ X.t ∣₂ ≡ coHomFun∙ 63 Reading.project C.a) × Q.Inputs

      module For (a : I.Full) where
        open I.For f a public using (Trial; label)
        module S = I.Selection f using (Choice; ref; section; module S; obtain)
        module With (p : OK) where
          private
            module L = MarkedPartialLift.Over.On.Along X₃ o₃ ready presented v U⁺ Reading.character
              (coHomFun∙ 60 Reading.project C.augmented) (coHomFun∙ 63 Reading.project C.a) Reading.marked
              g (snd (snd (snd p))) (fst (snd p)) (fst (snd (snd p)))
              using (marked-reference; reference; over)
            abstract
              apply : f ∘∙ g ≡ L.reference
              apply = V.applied g bit
              chosen : T.∥ S.Choice ∥₁
              chosen = S.obtain ProbeWideSelect.source ProbeWideSelect.live
                (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ V.third bit ∙ fst p)
                (T.map (λ { ((j , _) , e) → S.S.extract j (e ∙ sym apply) }) L.over)
          abstract
            obtain : T.∥ Trial ∥₁
            obtain = T.map2 (λ l w → l ,
              subst (MarkedPartialLift.Over.On.Good X₃ o₃ ready presented v U⁺ Reading.character
                (coHomFun∙ 60 Reading.project C.augmented) (coHomFun∙ 63 Reading.project C.a) Reading.marked)
                (sym (S.S.over (S.section l) ∙ apply)) L.marked-reference , w) chosen (A.extend a)
