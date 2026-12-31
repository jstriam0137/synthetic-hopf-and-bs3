{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFinalTransfer where

-- Match the two actual labels using the same fifth operation and
-- one extension of it. Transport the score and every 63-class before
-- applying the line character.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)

open import ThreeCellLines using (third)
import ProbeEarlyPair
import ProbeEarlyTransfer
import ProbeNinthComparison
import ProbeSwitchScore
import ProbeCommonBase
import ProbeCommonTrial
import ProbeMeasuredLine
import ProbeFinalTrial
import PartialFifthOperation as Partial

open import ProbeContext using (U⁺)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open ProbeEarlyPair.Over tower using (Pair; last; Reach; view; module At-test)
  open ProbeNinthComparison.Over tower using (Hit)
  open ProbeCommonBase.Over tower using (Common)
  open ProbeCommonTrial.Over.At.Side tower using (OK; module For)
  module With (reach : Reach) (a : Pair) (v : Realization) where
    module A = ProbeEarlyTransfer.Over.With tower reach a v using (Choice; module On; module Compare)
    open At-test reach using (Details)
    module V = Partial.Over false X₃ o₃ ready presented v using (module A; extend)
    open V.A using () renaming (Observation to Full)
    module Fixed (c₀ : A.Choice) where
      datum : (g : U⁺ →∙ Y) → Details a (view g) → Common
      datum g d = A.On.B.common c₀ g d
      module At (g : U⁺ →∙ Y) (d : Details a (view g)) (p : OK (datum g d) v) where
        module F = ProbeFinalTrial.Over.With tower (datum g d) v
          using (module S; module F; module Given; module V; Extension; h)
        module C = ProbeSwitchScore.Over.With.Change tower reach a v c₀ g d F.V.bit
          using (row; tag; same; g′; d′; module R₀)
        module G = F.Given p using (clear; fifth; obtain; trial)
        Chosen = F.S.With.Chosen C.row
        abstract
          exists : T.∥ Chosen ∥₁
          exists = G.obtain C.row
          marked : (s : Chosen) → C.R₀.score (fst s) ≡ false
          marked s = sym (C.same (C.R₀.third (fst s))) ∙ snd s
        pack : (s : F.F.Section) → C.R₀.score s ≡ false → F.S.Choice
        pack s e = C.row , s , C.same (C.R₀.third s) ∙ e

      module Compare (hit : Hit) (g g′ : U⁺ →∙ Y)
          (d : Details a (view g)) (d′ : Details a (view g′))
          (p : OK (datum g d) v) (p′ : OK (datum g′ d′) v)
          (tags : T.∥ last g ≡ last g′ ∥₁) (x : Full) where
        module L = At g d p
        module R₀ = At g′ d′ p′
        module Left = For (datum g d) v x using (Trial; label)
        module Right = For (datum g′ d′) v x using (Trial; label)
        Result = Σ[ b ∈ Left.Trial ] Σ[ b′ ∈ Right.Trial ] Left.label b ≡ Right.label b′
        private
          abstract
            close : T.∥ last L.C.g′ ≡ last R₀.C.g′ ∥₁
            close = T.map (λ h → sym L.C.tag ∙ h ∙ R₀.C.tag) tags
          module Carry (l : L.Chosen) where
            module J = A.Compare hit c₀ L.C.g′ R₀.C.g′ L.C.d′ R₀.C.d′ R₀.G.fifth
              L.G.clear R₀.G.clear (fst l) using (Result; obtain)
            make : J.Result → L.F.Extension x → Result
            make (s , score , high) e =
              L.G.trial x e (L.C.row , l) ,
              R₀.G.trial x e (R₀.pack s (sym score ∙ L.marked l)) ,
              cong (ProbeMeasuredLine.L.scale third) (sym (high (fst (fst e))))
            abstract
              obtain : T.∥ Result ∥₁
              obtain = T.map2 make (J.obtain close) (V.extend x)
        abstract
          obtain : T.∥ Result ∥₁
          obtain = T.rec T.squash₁ Carry.obtain L.exists
