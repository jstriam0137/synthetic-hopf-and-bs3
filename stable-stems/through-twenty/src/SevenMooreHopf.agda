{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SevenMooreHopf where

-- The primary Hopf invariant of every value of ⟨ν₇,Eu,Eβ⟩.
-- Here u is any extension of η₉ and β has nonzero stable top.
-- The result has no sign ambiguity since π₂₁(S¹³) has exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import StableStems.Vanishing using (fifth-stem)
open import LowProducts using (ν)
open import ThreeByThree using (Period)
open import PeriodCharts using (along; period; both)
open import EighthClassification using (eighth-stem)
open import SevenFibreHopf using (H; James)
open import SevenRestriction using (encode) renaming (u to column)
open import SuspensionComposition using (iterate; module Along)
open import SixMooreValue public using (d; M; j; q; Extension; nonzero)
import HigherStems.Toda as Toda
import JamesCupLift
import SixthFibre
import SevenBinaryHopf
import FourteenNuTorsion
import BinaryMooreHopf

module Cup = JamesCupLift.At 4
module Test (u : M →∙ S₊∙ 9) (β : S₊∙ 19 →∙ M) where
  module B = Toda.Bracket (ν 2) (suspFun∙ (fst u)) (suspFun∙ (fst β))
  top = fst (iterate 18 10 2) ∣ q ∘∙ β ∣₂

  module At (h : James) (p : Cup.Agreement encode column h) where
    private
      module J = BinaryMooreHopf.Along 9 (ν 1) h (fst p) using (module At)
      module U = J.At 18 u β using (module Proof; module T₀)
      open SevenBinaryHopf.At h p using (kernel)
      abstract
        two : (x : π' 21 (S₊∙ 13)) → Period 2 (π'Gr 20 (S₊∙ 13)) x
        two = along 2 (eighth-stem 3) (both 2 (period 1 1) (period 1 1))

        normalize : top ≡ U.T₀.top
        normalize = Along.computes 18 10 2 (q ∘∙ β)

    abstract
      reads : Extension u → ∣ u ∘∙ β ∣₂ ≡ 1π' 19 → ¬ (top ≡ 1π' 21) →
        (x : π' 21 (S₊∙ 7)) → B.Member x → fst (H h 19) x ≡ top
      reads ext null nz x m = U.Proof.reads
        (isConnectedSubtr 13 4 (SixthFibre.On.connected h p))
        (nonzero u ext) (λ z → nz (normalize ∙ z)) null (isContr→isProp (fifth-stem 0))
        (two U.T₀.top) kernel
        (λ v → kernel ∣ ν 2 ∘∙ v ∣₂ (FourteenNuTorsion.twice ∣ v ∣₂)) x m
        ∙ sym normalize
