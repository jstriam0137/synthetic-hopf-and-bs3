{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChartExtension where

-- The two local charts are sufficient. In particular no stable
-- chart, distinguished axis or choice of nullhomotopy is required
-- in addition to those two equivalences.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; idIso; compIso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (prodIso; Σ≡Prop)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import UnstableClient using (hopf)
open import ChosenCharts
open import ElevenCubic using (A; D)
open import ElevenThreePrimary using (Root; x)
import CubicGenerator as G
import ElevenCanonicalTwo
import ElevenJamesChoice
import FiniteSelector
import HigherStems as H
import NinthCharts
import TenthConverses
import TenthChoices
import TenthSuspensions
open import NineDetector using (Choice)
import SixthChoice
import ElevenLowChoices as Low
import ElevenStability as Stable₁₁
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (EquivPresDiscrete)

-- Order the cubic roots by their coordinates on S⁵. The class x
-- determines the entire root, including its lower marked point.
module Order (e : GroupEquiv (K ⊕ C 504) A) where
  private
    labels : Iso (fst (K ⊕ C 504)) (Fin 2016)
    labels = compIso (prodIso (Iso-Fin×Fin-Fin· {2} {2}) idIso) (Iso-Fin×Fin-Fin· {4} {504})
    key : Root → ℕ
    key w = fst (Iso.fun labels (invEq (fst e) (x w)))
    abstract
      determined : (r s : Root) → x r ≡ x s → r ≡ s
      determined r s p = Σ≡Prop (λ a t u → Σ≡Prop (λ _ → GroupStr.is-set (snd A) _ _)
        (G.independent (a , t) (a , u))) (Σ≡Prop (λ _ → GroupStr.is-set (snd D) _ _) p)

      separates : (r s : Root) → key r ≡ key s → r ≡ s
      separates r s p = determined r s
        (sym (secEq (fst e) (x r)) ∙ cong (fst (fst e))
          (isoFunInjective labels _ _ (toℕ-injective {k = 2016} p)) ∙ secEq (fst e) (x s))

  root : Root
  root = fst (FiniteSelector.Least.At.choose key separates 2 G.Fibre.three)

  module Chart = ElevenCanonicalTwo.Integral root
  abstract
    binary : Low.FiveChoice
    binary = SixthChoice.select {n = 2016}
      (compEquiv (invEquiv (isoToEquiv labels)) (fst e))
      (EquivPresDiscrete (fst (Chart.stable 0)) (discreteFin {504}))
      (fst Stable₁₁.stabilize) ElevenCanonicalTwo.d Low.five-exists

  module Higher = Low.Higher root binary

-- Both ways of obtaining the marks use the same chart assembly.
-- The two S⁵ charts and the S⁶ chart in stem ten are retained verbatim.
module Assemble (c : Choice) (w : Root) (u : Low.FiveChoice) (a : Inputs)
  (sixteen-six : GroupEquiv TenthChoices.Full (TenthSuspensions.A 6)) where
  module N = NinthCharts.Charts c
  module Tn = TenthConverses.FromChoice c
  module L = ElevenJamesChoice.With c
  module E = ElevenCanonicalTwo.Integral w
  module Higher = Low.Higher w u
  module Spectrum where
    nine = N.section
    eleven = E.spectrum

  charts : All
  All.nine charts = N.at
  All.eleven charts = E.stable
  All.twelve-two charts = N.twelve-two
  All.thirteen-two charts = Tn.thirteen-two
  All.fourteen-two charts = compGroupEquiv L.three (hopf 11)
  All.twelve-three charts = N.twelve-three
  All.thirteen-three charts = Tn.on-three
  All.fourteen-three charts = L.three
  All.thirteen-four charts = N.thirteen-four
  All.fourteen-four charts = Tn.fourteen-four
  All.fifteen-four charts = L.four
  All.fourteen-five charts = N.fourteen-five
  All.fifteen-five charts = Inputs.fifteen-five a
  All.sixteen-five charts = Inputs.sixteen-five a
  All.fifteen-six charts = N.fifteen-six
  All.sixteen-six charts = sixteen-six
  All.seventeen-six charts = Higher.six SixthChoice.choice
  All.sixteen-seven charts = N.sixteen-seven
  All.seventeen-seven charts = Tn.seventeen-seven
  All.eighteen-seven charts = E.seven
  All.seventeen-eight charts = N.seventeen-eight
  All.eighteen-eight charts = Tn.eighteen-eight
  All.nineteen-eight charts = E.eight
  All.eighteen-nine charts = N.eighteen-nine
  All.twenty-nine charts = E.nine
  All.nineteen-ten charts = N.nineteen-ten
  All.twenty-one-ten charts = E.ten
  All.twenty-two-eleven charts = E.eleven
  All.twenty-three-twelve charts = E.twelve

module With (a : Inputs) where
  b = TenthConverses.fifteen-five (Inputs.fifteen-five a)
  module O = Order (Inputs.sixteen-five a)
  open Assemble (fst b) O.root O.binary a (TenthConverses.FromBoth.sixteen-six b) public

extend : Inputs → All
extend = With.charts

section : (a : Inputs) → restrict (extend a) ≡ a
section a = refl

abstract
  simultaneous : T.∥ All ∥₁
  simultaneous = T.rec T.squash₁ (λ u → T.map
    (λ v → extend record { fifteen-five = u ; sixteen-five = v })
    H.UnstableEleven.sixteen-five) H.UnstableTen.five
