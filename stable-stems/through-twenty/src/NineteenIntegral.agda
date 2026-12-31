{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenIntegral where

-- The two stable Toda axes, the first 11-primary class and the
-- suspended cubic James generator form the full nineteenth stem.

private module NineteenUpperCharts where
  -- Adjacent suspension is carried to the identity, the inclusion
  -- of the torsion subgroup or the projection dropping the free rank.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
  open import ChosenCharts using (C; _⊕_)
  open import NineteenCoordinates using (Model; module S; module Given)
  open import NineteenOddFactors using (module R)
  open import PrimeTransfer using (Reduced)
  open import NineteenUpperCoordinates using (A₁₈; A₁₉; E₁₈; E₁₉)
  open import NineteenCritical using (module W)
  open import NineteenMiddleColumns using (A₁₅; A₁₆; A₁₇; E₁₅; E₁₆)
  open import NineteenRimParity using (stable; wν)
  import StemSeven.CoprimeSplit as CRT
  import NineteenUpperCoordinates as U
  import NineteenRimCoordinates as T
  open IsGroupHom

  Lower = C 2 ⊕ Model
  square : fst Lower
  square = fone , GroupStr.1g (snd Model)

  module With (small : Reduced 3 (S.G 0)) (three : GroupEquiv (C 3) R.group) where
    open Given small three public

    thirty-eight-nineteen : GroupEquiv Model A₁₉
    thirty-eight-nineteen = compGroupEquiv assemble U.thirty-eight-nineteen

    thirty-seven-eighteen : GroupEquiv Model A₁₈
    thirty-seven-eighteen = compGroupEquiv assemble U.thirty-seven-eighteen

    lower-chart : GroupEquiv Lower T.Model
    lower-chart = CRT.product idGroupEquiv assemble

    thirty-six-seventeen : GroupEquiv Lower A₁₇
    thirty-six-seventeen = compGroupEquiv lower-chart T.thirty-six-seventeen

    thirty-five-sixteen : GroupEquiv Lower A₁₆
    thirty-five-sixteen = compGroupEquiv lower-chart T.thirty-five-sixteen

    thirty-four-fifteen : GroupEquiv Lower A₁₅
    thirty-four-fifteen = compGroupEquiv lower-chart T.thirty-four-fifteen

    abstract
      mark : fst (fst thirty-six-seventeen) square ≡ wν
      mark = cong (fst (fst T.thirty-six-seventeen)) (≡-× refl (pres1 (snd assemble))) ∙ T.mark

      fifteen : (z : fst Lower) → fst E₁₅ (fst (fst thirty-four-fifteen) z) ≡ fst (fst thirty-five-sixteen) z
      fifteen z = T.fifteen (fst (fst lower-chart) z)

      sixteen : (z : fst Lower) → fst E₁₆ (fst (fst thirty-five-sixteen) z) ≡ fst (fst thirty-six-seventeen) z
      sixteen z = T.sixteen (fst (fst lower-chart) z)

      stabilizes : (z : fst Lower) → fst stable (fst (fst thirty-six-seventeen) z) ≡
        fst (fst (nineteenth-stem 25)) (snd z)
      stabilizes z = T.stabilizes (fst (fst lower-chart) z)

      eighteen : (z : fst Model) → fst E₁₈ (fst (fst thirty-seven-eighteen) z) ≡
        fst (fst thirty-eight-nineteen) z
      eighteen z = U.eighteen (fst (fst assemble) z)

      nineteen : (z : fst Model) → fst E₁₉ (fst (fst thirty-eight-nineteen) z) ≡
        fst (fst thirty-nine-twenty) (pos 0 , z)
      nineteen z = U.nineteen (fst (fst assemble) z)

      twenty : (z : fst Model) → fst W.E (fst (fst thirty-nine-twenty) (pos 0 , z)) ≡
        fst (fst (nineteenth-stem 0)) z
      twenty z = U.twenty (fst (fst assemble) z)

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import ChosenCharts using (_⊕_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G)
open import NineteenCoordinates public using (Model; a; b; c; d)
open NineteenUpperCharts public using (Lower; square)

import NineteenEtaCoordinates as Eta
import NineteenOddTernary

module T = NineteenOddTernary.Stable
module Chart = NineteenUpperCharts.With T.reduced T.chart
open Chart public using (first; second; third; section-ξ; section-σ̄;
  fifteen; sixteen; eighteen; nineteen; twenty; stabilizes; mark; assemble; odd)

nineteenth-stem : (k : ℕ) → GroupEquiv Model (Stem.G 19 k)
nineteenth-stem = Chart.nineteenth-stem

section : (k : ℕ) → GroupEquiv Model (G 19 k)
section = Chart.section

thirty-four-fifteen : GroupEquiv Lower (π'Gr 33 (S₊∙ 15))
thirty-four-fifteen = Chart.thirty-four-fifteen

thirty-five-sixteen : GroupEquiv Lower (π'Gr 34 (S₊∙ 16))
thirty-five-sixteen = Chart.thirty-five-sixteen

thirty-six-seventeen : GroupEquiv Lower (π'Gr 35 (S₊∙ 17))
thirty-six-seventeen = Chart.thirty-six-seventeen

thirty-seven-eighteen : GroupEquiv Model (π'Gr 36 (S₊∙ 18))
thirty-seven-eighteen = Chart.thirty-seven-eighteen

thirty-eight-nineteen : GroupEquiv Model (π'Gr 37 (S₊∙ 19))
thirty-eight-nineteen = Chart.thirty-eight-nineteen

thirty-nine-twenty : GroupEquiv (ℤGroup ⊕ Model) (π'Gr 38 (S₊∙ 20))
thirty-nine-twenty = Chart.thirty-nine-twenty

abstract
  fourth : fst (fst (nineteenth-stem 0)) d ≡ T.generator
  fourth = Chart.fourth ∙ T.marked

open Eta public using (times-η)
module Product (k : ℕ) where
  open Eta.At k public using (product; read; long; short)
  open Eta.At.Given k (section k) (section-ξ k) public using (formula)
