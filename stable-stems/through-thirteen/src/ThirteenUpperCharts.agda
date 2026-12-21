{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenUpperCharts where

-- The integral upper groups of the thirteenth stem. The binary
-- coordinates are given by Whitehead products and the marked
-- twelfth-stem generators composed with η. We retain the normalized
-- lift of α₁β₁ as the odd coordinate throughout.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; idGroupHom; compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open IsGroupHom
open import SuspensionComposition using (iterate)
open import SevenSplit using (C₂; module Extend)
open import ThirteenComplete using (C₃; module Base; αβ; twenty-two-nine; twenty-three-ten; twenty-seven-fourteen)
open import ThirteenJames
open import ThirteenUpper
open import StableSecond using (second-stem)
open import StableStems.ClassicalLow using (first)
open import LowProducts using (ν)
import ThirteenDescent as D
import ThirteenColumns as C
import ThirteenOddSpheres as Odd
open import StemSeven.JamesCyclicImage using (module Argument)
import ThirteenSplitting as N
import ThirteenPresentation as P
import FourteenCoordinates as F
import FourteenParity as H
import BinaryPassage as Passage

private
  comm₁₁ = π'-comm 22 {A = S₊∙ 11}
  comm₁₂ = π'-comm 23 {A = S₊∙ 12}

  module First = Passage.Step comm₁₁ H₁₁ c₁₁ twice₁₁ live₁₁ spans₁₁
    idGroupHom (λ x p → cong (fst H₁₁) p ∙ pres1 (snd H₁₁))
    E₁₀ Ten.suspends D.ten-mono Ten.exact

  module L = Passage.Through (iterate 22 9 2) (iterate 24 11 3) cancel₁₀ a₁₀ Base.chart projects
  module U = Passage.Through (iterate 23 10 2) (iterate 25 12 2) cancel₁₁ a₁₁ Base.chart projects

  abstract
    lift₁₁ : (x : fst A₁₁) → isInKer H₁₁ x → isInIm a₁₂ (fst E₁₁ x)
    lift₁₁ x z = T.rec T.squash₁ (λ { (v , e) → T.map
      (λ { (u , t) → u , t ∙ cong (fst E₁₁) e }) (L.covers v) }) (Ten.exact x z)

    lift₁₂ : (x : fst A₁₂) → isInKer H₁₂ x → isInIm (compGroupHom a₁₂ E₁₂) (fst E₁₂ x)
    lift₁₂ x z = T.rec T.squash₁ (λ { (v , e) → T.map
      (λ { (u , t) → u , t ∙ cong (fst E₁₂) e }) (U.covers v) }) (Eleven.exact x z)

  module Second = Passage.Step comm₁₁ H₁₁ c₁₁ twice₁₁ live₁₁ spans₁₁
    E₁₁ C.zero a₁₁ (λ i → Ten.suspends (fst a₁₀ i)) L.injective lift₁₁
  module Before = Extend C₃ A₁₁ a₁₁ comm₁₁ c₁₁ twice₁₁

  abstract
    lift : (x : fst A₁₂) → isInKer H₁₂ x → isInIm Second.hom x
    lift x z = T.rec T.squash₁ (λ { (v , e) → T.map
      (λ { (u , t) → u , t ∙ e }) (Second.covers v) }) (Eleven.exact x z)

  module Third = Passage.Step comm₁₂ H₁₂ c₁₂ twice₁₂ live₁₂ spans₁₂
    idGroupHom (λ x p → cong (fst H₁₂) p ∙ pres1 (snd H₁₂))
    Second.hom (λ z → Eleven.suspends (fst Before.hom z)) Second.injective lift

  module Fourth = Passage.Step comm₁₂ H₁₂ c₁₂ twice₁₂ live₁₂ spans₁₂
    E₁₂ invisible₁₂ a₁₂ (λ i → Eleven.suspends (fst a₁₁ i)) U.injective lift₁₂

twenty-four-eleven : GroupEquiv (DirProd (DirProd C₂ C₃) C₂) A₁₁
twenty-four-eleven = compGroupEquiv (GroupEquivDirProd twenty-three-ten idGroupEquiv)
  (First.chart (λ x → T.∣ x , refl ∣₁))

twenty-five-twelve : GroupEquiv (DirProd (DirProd C₃ C₂) C₂) A₁₂
twenty-five-twelve = Third.chart (λ x → T.∣ x , refl ∣₁)

twenty-six-thirteen : GroupEquiv (DirProd C₃ C₂) A₁₃
twenty-six-thirteen = Fourth.chart D.twelve

module OnNine where
  private module Reflect = Argument E₉ idGroupHom D.nine-mono
  chart = twenty-two-nine
  private read = fst (fst chart)
  abstract
    binary : read ((1 , tt) , (0 , tt)) ≡ P.relation
    binary = cong (invEq (fst N.coordinates)) (≡-× refl (pres1 (snd Base.chart)) ∙ sym N.first)
      ∙ retEq (fst N.coordinates) _

    odd : read ((0 , tt) , (1 , tt)) ≡ Odd.Nine.generator
    odd = Reflect.transfer _ _ (odd₁₀ ∙ sym (presinv (snd E₉) _))

module OnTen where
  chart = twenty-three-ten
  private read = fst (fst chart)
  abstract
    binary : read ((1 , tt) , (0 , tt)) ≡ fst E₉ P.relation
    binary = cong (fst E₉) OnNine.binary

    odd : read ((0 , tt) , (1 , tt)) ≡ Odd.Ten.generator
    odd = odd₁₀

module OnEleven where
  chart = twenty-four-eleven
  private read = fst (fst chart)
  abstract
    whitehead : read (((1 , tt) , (0 , tt)) , (0 , tt)) ≡ S.∣ C.W₁₁.W.w ∘∙ ν 16 ∣₂
    whitehead = First.first (fst (fst twenty-three-ten) ((1 , tt) , (0 , tt))) ∙ square₁₁

    correction : read (((0 , tt) , (0 , tt)) , (1 , tt)) ≡ c₁₁
    correction = cong (λ x → fst First.hom (x , (1 , tt))) (pres1 (snd twenty-three-ten))
      ∙ First.last

    odd : read (((0 , tt) , (1 , tt)) , (0 , tt)) ≡ Odd.Eleven.generator
    odd = First.first (fst a₁₀ (1 , tt)) ∙ cong (fst E₁₀) odd₁₀ ∙ presinv (snd E₁₀) _

module OnTwelve where
  chart = twenty-five-twelve
  private read = fst (fst chart)
  abstract
    whitehead : read (((0 , tt) , (1 , tt)) , (0 , tt)) ≡
      fst C.D₁₂.attaching (fst (fst (second-stem 19)) (1 , tt))
    whitehead = Third.first ((0 , tt) , (1 , tt)) ∙ Second.last ∙ sym C.low-column

    correction : read (((0 , tt) , (0 , tt)) , (1 , tt)) ≡ c₁₂
    correction = Third.last

    odd : read (((1 , tt) , (0 , tt)) , (0 , tt)) ≡ Odd.Twelve.generator
    odd = Third.first ((1 , tt) , (0 , tt)) ∙ Second.first (1 , tt)
      ∙ cong (fst (iterate 22 9 2)) odd₁₀ ∙ presinv (snd (iterate 22 9 2)) _

module OnThirteen where
  chart = twenty-six-thirteen
  private read = fst (fst chart)
  abstract
    whitehead : read ((0 , tt) , (1 , tt)) ≡
      fst C.D₁₃.attaching (fst (fst (first 22)) (1 , tt))
    whitehead = Fourth.last ∙ sym C.high-column

    odd : read ((1 , tt) , (0 , tt)) ≡ Odd.Thirteen.generator
    odd = Fourth.first (1 , tt) ∙ cong (fst (iterate 22 9 3)) odd₁₀ ∙ presinv (snd (iterate 22 9 3)) _

module OnFourteen where
  chart = twenty-seven-fourteen
  private read = fst (fst chart)
  abstract
    free : read (pos 1 , (0 , tt)) ≡ F.free
    free = cong (invEq (fst F.coordinates)) (≡-× refl (pres1 (snd Base.chart)) ∙ sym F.free-point)
      ∙ retEq (fst F.coordinates) _

    odd : read (pos 0 , (1 , tt)) ≡ Odd.Fourteen.generator
    odd = cong (invEq (fst F.coordinates)) (≡-× refl Base.marked ∙ sym (F.section-point αβ))
      ∙ retEq (fst F.coordinates) _
      ∙ H.Detect.distinguishes _ _ (F.lift-zero αβ)
          (cong (fst H.H) (sym (presinv (snd E₁₃) _)) ∙ H.first-invariant Odd.Thirteen.generator)
          (F.section αβ ∙ sym Odd.Fourteen.projects)
