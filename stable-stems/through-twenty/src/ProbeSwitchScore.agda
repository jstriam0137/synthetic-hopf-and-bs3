{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeSwitchScore where

-- Compare the score after the fourth-row correction with the
-- original score, prepending the selected third-row path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)
open import SuspendedProjectiveClass using (K)
import TwentyRelativeDomain
open import ProbeWideMark using (W; to-U)

open import ProbeProjectiveRestriction using (W′; restrict)
import ProbeEarlyPair
import ProbeEarlyTransfer
import ProbeFrontObservation
import ProbeFrontNull
import ProbeSwitchView
import SwitchReading

open import ProbeContext using (U⁺)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization; Y)

  open ProbeEarlyPair.Over tower using (Pair; first; last; Reach; View; view; module At-test)
  open ProbeFrontObservation.Over tower using (target; module At)
  open ProbeSwitchView.Over tower using (observe)
  module With (reach : Reach) (a : Pair) (v : Realization) where
    module A = At reach v using (Choice; module By; module V)
    module V = A.V
    module T₀ = ProbeSwitchView.Over.At tower v using (f; view; base; row; agrees)
    module B = ProbeEarlyTransfer.Over.With tower reach a v using (module On)
    open At-test reach using (Details)
    module Change (c₀ : A.Choice) (g : U⁺ →∙ Y) (d : Details a (view g)) (b : Bool) where
      g′ : U⁺ →∙ Y
      g′ = T₀.f b ∘∙ g
      private
        path : view g ≡ view g′
        path = funExt λ x → T₀.view b (fst g x)
      d′ : Details a (view g′)
      d′ = subst (Details a) path d
      module L = B.On c₀ g d using (module B)
      module R₀ = B.On c₀ g′ d′ using (module B; module S; score; third)
      row = T₀.row b
      prepend : R₀.B.Null → L.B.Null
      prepend n w = row (fst g (fst to-U w)) ∙ n w
      private
        z = fst (v (3 , tt))
        y : typ W → typ Y
        y w = fst g (fst to-U w)
        open TwentyRelativeDomain.On false X₃ o₃ using (m)
        abstract
          zero : (w : typ W) → fst m (fst (fst (y w))) ≡ pt (K 60)
          zero w = cong (λ u → fst m (fst u)) (fst d w) ∙ ProbeFrontNull.Over.on-W tower reach w

        module Read (w : typ W) = SwitchReading.On observe (λ r → fst (fst r)) (fst z)
          (target w) (pt (K 60)) (λ x → A.By.view c₀ x w)
          (y w) (fst (T₀.f b) (y w)) (T₀.view b (y w)) (row (y w))
          (T₀.agrees b (y w) (zero w)) using (same)

        abstract
          equal : (n : R₀.B.Null) (u : typ W′) →
            fst (L.B.data₀ (prepend n)) (fst restrict u) ≡ fst (R₀.B.data₀ n) (fst restrict u)
          equal n u = Read.same w (fst d w) (fst d′ w)
            (λ i → fst (subst-filler (Details a) path d i) w) (n w)
            where
            w : typ W
            w = fst restrict u
      abstract
        same : (n : R₀.B.Null) → fst L.B.mark (prepend n) ≡ fst R₀.B.mark n
        same n = L.B.computes (prepend n)
          ∙ V.same (L.B.data₀ (prepend n)) (R₀.B.data₀ n) (equal n)
          ∙ sym (R₀.B.computes n)

        tag : last g ≡ last g′
        tag = funExt λ x → T₀.base b (fst g x)
