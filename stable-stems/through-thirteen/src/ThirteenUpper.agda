{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenUpper where

-- The two James corrections, and the common odd summand. In each
-- dimension the correction is killed after two suspensions. Its
-- invariant is still visible after one suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open IsGroupHom
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableSecond using (second-stem)
open import SevenSplit using (C₂)
open import LowProducts using (ν)
open import MuProduct using (module Right)
open import ThirteenJames
open import ThirteenComplete using (C₃; module Base; twenty-three-ten)
import ThirteenDescent as D
import ThirteenKernel as K
import ThirteenPresentation as P
import ThirteenColumns as C
import ThirteenSplitting as N
import ThirteenOddSpheres as Odd
import TwelfthUpperCharts
import TwelfthStable
import TwelfthTenChart
import CyclicCorrection
import WhiteheadReadout as W
import ZetaTail

private
  module Marks = TwelfthUpperCharts.At TwelfthStable.nonzero
  module A = Chart 1 Eleven.Z (second-stem 17)
  module B = CyclicCorrection.Column 23 11 (third-stem 14) TwelfthTenChart.ten Ten.P
    (cong (fst Ten.P) (third-stem-at-one 14) ∙ sym TwelfthTenChart.at-one)
  module V = Chart 23 Ten.Z (third-stem 14)
  module Z = ZetaTail.Column (compGroupHom C.D₁₂.attaching H₁₂) 1 (second-stem 19)

abstract
  twice₁₁ : pos 2 ℤ[ A₁₁ ]· c₁₁ ≡ 1π' 24
  twice₁₁ = Right.twice (S₊∙ 11) 20 Marks.generator

  twice₁₂ : pos 2 ℤ[ A₁₂ ]· c₁₂ ≡ 1π' 25
  twice₁₂ = Right.twice (S₊∙ 12) 21 Marks.second-generator

  live₁₁ : ¬ isInKer H₁₁ c₁₁
  live₁₁ p = snotz (V.detect 12 (sym low ∙ p))

  live₁₂ : ¬ isInKer H₁₂ c₁₂
  live₁₂ p = W.TwoCases.live (second-stem 17) (sym high ∙ p)

  spans₁₁ : (x : fst A₁₁) → Σ[ k ∈ ℕ ] pos k ℤ[ Ten.Z ]· fst H₁₁ c₁₁ ≡ fst H₁₁ x
  spans₁₁ x = let k , e = B.generates (fst H₁₁ x) (Ten.killed x)
              in k , cong (pos k ℤ[ Ten.Z ]·_) low ∙ e

  spans₁₂ : (x : fst A₁₂) → Σ[ k ∈ ℕ ] pos k ℤ[ Eleven.Z ]· fst H₁₂ c₁₂ ≡ fst H₁₂ x
  spans₁₂ x = k , cong (pos k ℤ[ Eleven.Z ]·_) high ∙ A.generates (fst H₁₂ x)
    where
    k : ℕ
    k = fst (invEq (fst (second-stem 17)) (fst H₁₂ x))

  invisible₁₂ : (x : fst A₁₂) → isInKer E₁₂ x → isInKer H₁₂ x
  invisible₁₂ x p = T.rec (S.squash₂ _ _) (λ { (v , q) → cong (fst H₁₂) (sym q)
    ∙ Z.zero (cong (fst H₁₂) C.low-column ∙ Eleven.suspends c₁₁) v })
    (C.D₁₂.preimage (9 , refl) (8 , refl) x p)

-- The odd coordinate agrees with the existing explicit lift from S⁵.
a₁₀ : GroupHom C₃ A₁₀
fst a₁₀ x = fst (fst twenty-three-ten) ((0 , tt) , x)
snd a₁₀ = makeIsGroupHom λ x y → pres· (snd twenty-three-ten) ((0 , tt) , x) ((0 , tt) , y)

a₁₁ = compGroupHom a₁₀ E₁₀
a₁₂ = compGroupHom a₁₁ E₁₁

private
  abstract
    triple : (b : fst C₂) → b ≡ pos 3 ℤ[ C₂ ]· b
    triple = ℤ/2-elim {A = λ b → b ≡ pos 3 ℤ[ C₂ ]· b} refl refl
    no-binary : isInKer N.read Odd.Nine.generator
    no-binary = triple _ ∙ sym (homPresℤ· N.read Odd.Nine.generator (pos 3))
      ∙ cong (fst N.read) Odd.Nine.three ∙ pres1 (snd N.read)

abstract
  projects : (x : fst C₃) → fst (iterate 22 9 5) (fst a₁₀ x) ≡ fst (fst Base.chart) x
  projects x = cong snd (secEq (fst N.coordinates) ((0 , tt) , fst (fst Base.chart) x))

  odd₁₀ : fst a₁₀ (1 , tt) ≡ Odd.Ten.generator
  odd₁₀ = cong (fst E₉) (cong (invEq (fst N.coordinates))
    (≡-× (sym no-binary) (Base.marked ∙ sym Odd.Nine.projects)) ∙ retEq (fst N.coordinates) _)
    ∙ presinv (snd E₉) _

  square₁₁ : fst E₁₀ (fst (fst twenty-three-ten) ((1 , tt) , (0 , tt))) ≡ S.∣ C.W₁₁.W.w ∘∙ ν 16 ∣₂
  square₁₁ = cong (fst P.up) (cong (invEq (fst N.coordinates))
    (≡-× refl (pres1 (snd Base.chart)) ∙ sym N.first) ∙ retEq (fst N.coordinates) _) ∙ P.suspends

  -- On these suspension images, the stable coordinate is faithful.
  cancel₁₀ : (x : fst A₁₀) → isInKer (iterate 22 9 5) x → isInKer (iterate 22 9 2) x
  cancel₁₀ x p = T.rec (S.squash₂ _ _) (λ { (y , q) → cong (fst (iterate 22 9 2)) (sym q)
    ∙ K.kernel y (cong (fst (iterate 22 9 5)) q ∙ p) }) (D.nine x)

  cancel₁₁ : (x : fst A₁₁) → isInKer (iterate 23 10 4) x → isInKer (iterate 23 10 2) x
  cancel₁₁ x p = T.rec (S.squash₂ _ _) (λ { (v , e) → sym e
    ∙ cong (fst E₁₂) (cancel₁₀ v (cong (fst (iterate 25 12 2)) e ∙ p))
    ∙ pres1 (snd E₁₂) }) (D.ten x)
