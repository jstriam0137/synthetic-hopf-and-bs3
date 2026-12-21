{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenUpperSuspension where

-- Suspension in the six unstable charts above S⁸. The ternary
-- coordinate persists all the way to the stable group. Each new
-- James coordinate lasts for exactly two consecutive spheres.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open IsGroupHom
open import SuspensionComposition using (iterate)
open import SevenSplit using (C₂; module Extend)
open import StemSeven.JamesCyclicImage using (module Argument)
open import ThirteenComplete using (C₃; module Base)
open import ThirteenJames
open import ThirteenUpper
open import ThirteenUpperCharts
import ThirteenSplitting as N
import FourteenCoordinates as F
import FourteenParity as H

v₉ = fst (fst OnNine.chart)
v₁₀ = fst (fst OnTen.chart)
v₁₁ = fst (fst OnEleven.chart)
v₁₂ = fst (fst OnTwelve.chart)
v₁₃ = fst (fst OnThirteen.chart)
v₁₄ = fst (fst OnFourteen.chart)
v₁₅ = fst (fst Base.chart)

private
  module Along {G B : Group₀} (f : GroupHom G B) where
    private
      module X = GroupStr (snd G)
      module Y = GroupStr (snd B)
    abstract
      keep : (x y z : fst G) → fst f x ≡ fst f y → fst f (x X.· z) ≡ fst f (y X.· z)
      keep x y z p = pres· (snd f) x z ∙ cong (Y._· fst f z) p ∙ sym (pres· (snd f) y z)

      erase : (x z : fst G) → isInKer f z → fst f (x X.· z) ≡ fst f x
      erase x z p = pres· (snd f) x z ∙ cong (fst f x Y.·_) p ∙ Y.·IdR _

  module Through = Argument (iterate 22 9 5) (iterate 22 9 2) cancel₁₀
  module Before = Extend C₃ A₁₁ a₁₁ (π'-comm 22 {A = S₊∙ 11}) c₁₁ twice₁₁
  module X = GroupStr (snd A₁₁)
  module Y = GroupStr (snd A₁₂)

  middle : fst C₃ → fst C₂ → fst A₁₂
  middle j b = fst E₁₁ (fst Before.hom (j , b))

  abstract
    drop₁₀ : (b : fst C₂) (j : fst C₃) →
      fst (iterate 22 9 2) (v₁₀ (b , j)) ≡ fst a₁₂ j
    drop₁₀ b j = Through.transfer (v₁₀ (b , j)) (fst a₁₀ j)
      (cong snd (secEq (fst N.coordinates) (b , v₁₅ j)) ∙ sym (projects j))

    drop₁₁ : (j : fst C₃) (c : fst C₂) →
      fst E₁₂ (middle j c) ≡ fst E₁₂ (fst a₁₂ j)
    drop₁₁ j = ℤ/2-elim {A = λ c → fst E₁₂ (middle j c) ≡ fst E₁₂ (fst a₁₂ j)}
      (cong (fst (iterate 23 10 2)) (Before.first j))
      (Along.erase (iterate 23 10 2) (fst a₁₁ j) c₁₁ low-dies)

    drop₁₂ : (j : fst C₃) (d : fst C₂) →
      fst E₁₃ (v₁₃ (j , d)) ≡ fst (iterate 24 11 2) (fst a₁₂ j)
    drop₁₂ j = ℤ/2-elim {A = λ d → fst E₁₃ (v₁₃ (j , d)) ≡ fst (iterate 24 11 2) (fst a₁₂ j)}
      (cong (fst (iterate 24 11 2)) (Y.·IdR _))
      (Along.erase (iterate 24 11 2) (fst a₁₂ j) c₁₂ high-dies)

abstract
  nine : (b : fst C₂) (j : fst C₃) → fst E₉ (v₉ (b , j)) ≡ v₁₀ (b , j)
  nine b j = refl

  ten : (b : fst C₂) (j : fst C₃) →
    fst E₁₀ (v₁₀ (b , j)) ≡ v₁₁ ((b , j) , (0 , tt))
  ten b j = sym (X.·IdR _)

  eleven : (b : fst C₂) (j : fst C₃) (c : fst C₂) →
    fst E₁₁ (v₁₁ ((b , j) , c)) ≡ v₁₂ ((j , c) , (0 , tt))
  eleven b j c = ℤ/2-elim {A = λ z → fst E₁₁ (v₁₁ ((b , j) , z)) ≡ middle j z}
    (Along.keep E₁₁ (fst E₁₀ (v₁₀ (b , j))) (fst a₁₁ j) (1π' 24) (drop₁₀ b j))
    (Along.keep E₁₁ (fst E₁₀ (v₁₀ (b , j))) (fst a₁₁ j) c₁₁ (drop₁₀ b j)) c
    ∙ sym (Y.·IdR _)

  twelve : (j : fst C₃) (c d : fst C₂) →
    fst E₁₂ (v₁₂ ((j , c) , d)) ≡ v₁₃ (j , d)
  twelve j c = ℤ/2-elim {A = λ d → fst E₁₂ (v₁₂ ((j , c) , d)) ≡ v₁₃ (j , d)}
    (Along.keep E₁₂ (middle j c) (fst a₁₂ j) (1π' 25) (drop₁₁ j c))
    (Along.keep E₁₂ (middle j c) (fst a₁₂ j) c₁₂ (drop₁₁ j c))

  thirteen : (j : fst C₃) (d : fst C₂) →
    fst E₁₃ (v₁₃ (j , d)) ≡ v₁₄ (pos 0 , j)
  thirteen j d = H.Detect.distinguishes _ _ (H.first-invariant (v₁₃ (j , d))) (F.lift-zero (v₁₅ j))
    (cong (fst E₁₄) (drop₁₂ j d) ∙ projects j ∙ sym (F.section (v₁₅ j)))
    ∙ sym (retEq (fst F.coordinates) _)
    ∙ cong (invEq (fst F.coordinates)) (F.section-point (v₁₅ j))

  fourteen : (n : ℤ) (j : fst C₃) → fst E₁₄ (v₁₄ (n , j)) ≡ v₁₅ j
  fourteen n j = cong snd (secEq (fst F.coordinates) (n , v₁₅ j))
