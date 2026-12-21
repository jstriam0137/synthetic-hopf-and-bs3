{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthReadings where

-- The first coordinate is the loop detector. The second can be
-- computed either by suspension or by the James invariant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import StableStems.ClassicalLow using (first)
open import TwelfthUpper using (module Diagram; module Obstructions)
open import TwelfthStem using (module Bounds)
import TwelfthUpperCharts
import BinaryProjection as P
open IsGroupHom using (pres1)
open Diagram

module At (nz : Bounds.Nonzero) where
  private module U = TwelfthUpperCharts.At nz
  module Chart = P.At U.twelve
  open Chart public using (read)
  open U using (twelve-first; twelve-second; coordinate; thirteen)

  opaque
    detector : (x : fst A₁₂) → fst coordinate x ≡ fst (read x)
    detector = Chart.computes coordinate P.first
      (cong (fst coordinate) twelve-first ∙ U.first-bit)
      (cong (fst coordinate) twelve-second ∙ U.second-bit)

    suspends : (x : fst A₁₂) → fst E₁₂ x ≡ fst (fst thirteen) (snd (read x))
    suspends = Chart.computes E₁₂ (compGroupHom P.second (GroupEquiv→GroupHom thirteen))
      (cong (fst E₁₂) twelve-first ∙ Twelve.Current.killed Obstructions.η₂₃ ∙ sym (pres1 (snd thirteen)))
      (cong (fst E₁₂) twelve-second ∙ U.second-suspension ∙ sym U.thirteen-one)

    james : (x : fst A₁₂) → fst H₁₂ x ≡ fst (fst (first 18)) (snd (read x))
    james = Chart.computes H₁₂ (compGroupHom P.second (GroupEquiv→GroupHom (first 18)))
      (cong (fst H₁₂) (twelve-first ∙ sym U.suspension) ∙ Eleven.suspends U.generator
        ∙ sym (pres1 (snd (first 18))))
      (cong (fst H₁₂) twelve-second ∙ U.second-james)

    formula : (x : fst A₁₂) → read x ≡ (fst coordinate x , invEq (fst thirteen) (fst E₁₂ x))
    formula x = sym (≡-× (detector x) (cong (invEq (fst thirteen)) (suspends x) ∙ retEq (fst thirteen) _))
