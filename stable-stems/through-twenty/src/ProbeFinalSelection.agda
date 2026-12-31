{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFinalSelection where

-- A branch evaluator which is coherent for a fixed datum already
-- descends to the selected pair. Only the existence of readings,
-- and the two comparisons in the bridge, are used here.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)
open import AdamsTerms using (H)

open import Cubical.Homotopy.Connected using (isConnectedPath)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import ThreeCellNormalized using (D)
import ProbeEarlyPair
import ProbeEarlyCompletion
import ProbeNinthComparison
import ProbeCommonBase
import ProbeCommonTrial
import ProbeFrontObservation
import ProbeAgreement
import ProbeFinalBridge
import MarkedComponent
import MarkedComponentRead
import TwentyRelativeOperation

import ProbeContext

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization)

  open ProbeEarlyPair.Over tower using (Pair; Lifts; Reach; module At-test)
  open ProbeNinthComparison.Over tower using (Hit)
  open ProbeCommonBase.Over tower using (Common)
  open ProbeCommonTrial.Over.At.Side tower using (OK; module For)
  open ProbeAgreement.Over.For tower using (Agree)
  module Op (v : Realization) = TwentyRelativeOperation.Over false X₃ o₃ ready presented v
    using (Observation; exists)
  module From (start : Realization → Type) where
    Eligible : Pair → Type
    Eligible a = Σ[ v ∈ Realization ] start v × Lifts v a
    Test = Σ[ v ∈ Realization ] start v × Op.Observation v
    Trial : Common → Test → Type
    Trial u i = For.Trial u (fst i) (snd (snd i))
    label : (u : Common) (i : Test) → Trial u i → fst (H D 63)
    label u i = For.label u (fst i) (snd (snd i))

    module Evaluate {S : Type} (level : isSet S)
        (read : Test → fst (H D 63) → S)
        (coherent : (i j : Test) (u w : Common) → ∣ u ∣₂ ≡ ∣ w ∣₂ →
          OK u (fst i) → OK w (fst j) → (s : Trial u i) (t : Trial w j) →
          read i (label u i s) ≡ read j (label w j t))
        (reach : Reach) (hit : Hit)
        (agree : (v w : Realization) → start v → start w → Agree v w) where
      private
        open At-test.At-row reach using (Final)
        open ProbeFrontObservation.Over.At tower reach using (Choice; exists; enough)
        module A (a : Pair) = ProbeFinalBridge.Over.With tower reach a using (module On; module Compare)
        module At (a : Pair) where
          module Run (i : Test) (r : Final (fst i) a) (c₀ : Choice (fst i)) where
            module B = A.On a (fst i) c₀ r using (u; valid)
            Data = Trial B.u i
            value : Data → S
            value b = read i (label B.u i b)
            abstract
              obtain : T.∥ Data ∥₁
              obtain = For.With.obtain B.u (fst i) (snd (snd i)) B.valid

          Input = Σ[ i ∈ Test ] Σ[ r ∈ Final (fst i) a ]
            Σ[ c₀ ∈ Choice (fst i) ] Run.Data i r c₀
          value : Input → S
          value (i , r , c₀ , b) = Run.value i r c₀ b
          module Two (i j : Test) (r : Final (fst i) a) (s : Final (fst j) a)
              (c₀ : Choice (fst i)) (b : Run.Data i r c₀) where
            module L = Run i r c₀ using (module B; value)
            module R₀ = Run j s c₀ using (module B; Data; value)
            module C = A.Compare a hit (fst i) (fst j)
              (agree (fst i) (fst j) (fst (snd i)) (fst (snd j))) c₀ r s using (middle; valid; same; module At)
            module B = C.At (snd (snd j)) using (Result; obtain)
            abstract
              fixed : (d : R₀.Data) → L.value b ≡ R₀.value d
              fixed d = T.rec (level (L.value b) (R₀.value d)) step B.obtain
                where
                step : B.Result → L.value b ≡ R₀.value d
                step (l , k , path) =
                  coherent i j L.B.u C.middle C.same L.B.valid C.valid b l
                  ∙ cong (read j) path
                  ∙ coherent j j R₀.B.u R₀.B.u refl R₀.B.valid R₀.B.valid k d

              same : (c₁ : Choice (fst j)) (d : Run.Data j s c₁) → L.value b ≡ Run.value j s c₁ d
              same c₁ d = T.rec (level (L.value b) (Run.value j s c₁ d)) step
                (inhabited (isConnectedPath 1 (enough (fst j)) c₀ c₁))
                where
                step : c₀ ≡ c₁ → L.value b ≡ Run.value j s c₁ d
                step q = subst (λ u → (k : Run.Data j s u) → L.value b ≡ Run.value j s u k) q fixed d

          abstract
            possible : Eligible a → T.∥ Input ∥₁
            possible (v , t , l) = T.rec2 T.squash₁ step
              (ProbeEarlyCompletion.Over.With.obtain tower reach v a l) (Op.exists v)
              where
              step : Final v a → Op.Observation v → T.∥ Input ∥₁
              step r x = T.rec T.squash₁ make (exists v)
                where
                pack : (u : Choice v) → Run.Data (v , t , x) r u → Input
                pack u b = (v , t , x) , r , u , b
                make : Choice v → T.∥ Input ∥₁
                make u = T.map (pack u) (Run.obtain (v , t , x) r u)

            unique : (p q : Input) → value p ≡ value q
            unique p q = Two.same (fst p) (fst q) (fst (snd p)) (fst (snd q))
              (fst (snd (snd p))) (snd (snd (snd p))) (fst (snd (snd q))) (snd (snd (snd q)))

        module Select = MarkedComponentRead.On {A = Pair} {S = S} Eligible At.Input level At.possible At.value At.unique
          using (module At)
      abstract
        chosen : MarkedComponent.On.Marked Eligible → S
        chosen = Select.At.chosen
