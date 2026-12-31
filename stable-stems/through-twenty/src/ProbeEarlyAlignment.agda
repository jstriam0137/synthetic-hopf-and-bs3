{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeEarlyAlignment where

-- A comparison on W′ and the first five tracks determine the
-- integral and ninth-slot comparisons for any two normalized maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)

open import ProbeTopMismatch using (connected) renaming (A to Tail)
import ProbeFrontControl
import ProbeFifthBase
import ProbeAgreement

import ProbeEarlyPair

import ProbeNinthComparison
open import ProbeContext using (U⁺)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (Realization; Y)

  open ProbeEarlyPair.Over tower using (Pair; Across; first; last; aligned; Low; Pin; Ready; Lifts;
    Reach; sample; view; module At-test; module Side)
  open ProbeNinthComparison.Over tower using (Core; module Change)

  module At-map (v w : Realization) (agreement : ProbeAgreement.Over.For.Agree tower v w)
      (g g′ : U⁺ →∙ Y) (j : Side.Pinned v g) (j′ : Side.Pinned w g′)
      (firsts : first g ≡ first g′) where
    private
      module L (h k : U⁺ →∙ Y) (p : Low h v) (q : Low k w) (u : Pin h) (s : Pin k)
          (e : first g ≡ first h) (f : first g′ ≡ first k) =
        ProbeFifthBase.Over.Pair tower h k v w p q agreement
          (sym e ∙ firsts ∙ f) (u ∙ sym s) using (moves)

    abstract
      tags : T.∥ last g ≡ last g′ ∥₁
      tags = T.rec2 T.squash₁ (λ { (h , p , u , e , a) (k , q , s , f , b) →
        T.map (λ t → a ∙ t ∙ sym b) (L.moves h k p q u s e f) }) j j′

  module At (reach : Reach) (a : Pair) where
    open At-test reach using (Details)
    module V = ProbeFrontControl.Over.At tower reach using (module Compare)
    module Given (g g′ : U⁺ →∙ Y) (d : Details a (view g)) (d′ : Details a (view g′)) where
      p = fst d
      p′ = fst d′
      path : sample (first g) p ≡ sample (first g′) p′
      path = snd (snd (snd d)) ∙ sym (snd (snd (snd d′)))
      e = cong fst path
      module Along (z : last g ≡ last g′) where
        u : (x : typ U⁺) → Core (fst g x) (fst g′ x)
        u = aligned g g′ e z
        module N = V.Compare g g′ p p′ u using (Match; quiet)
        matches : N.Match
        matches y i = snd (path i) y
        abstract
          quiet : Change.Quiet g g′ u
          quiet = N.quiet matches (fst (snd (snd d))) (fst (snd (snd d′)))
