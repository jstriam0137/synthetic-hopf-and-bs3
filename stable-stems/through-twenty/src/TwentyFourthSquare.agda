{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFourthSquare where

-- The marked sphere-spectrum class κν² is already the stabilization
-- of ν₄κ₇ν₂₁. Its successive suspensions specify involutions on S⁵
-- and S⁶ without any Toda choices.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST

private module SeventeenNuSwap where
  -- ν acquires a minus sign when it crosses a class in stem 17.
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'Gr; -π'; -Π)
  open import SuspensionComposition using (S; iterate; raise; module Along)
  open import ReadSuspensions using (on-map)
  open import JoinInterchange using (normalize-many)
  import GradedInterchange as Sign
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)

  module At (a : S 6 →∙ S 3) where
    pre = Pre.With.At.by (raise 6 3 58 a) (S 45)
    post = π'∘∙Hom 65 (raise 6 3 42 a)
    E = iterate 57 40 5
    F = iterate 57 40 8
    module Swap (g : S 57 →∙ S 40) = Sign.Square.Raised 6 3 57 40 a g refl refl refl refl
      (fst (Along.ordinary 6 3 58 a)) (fst (Along.ordinary 6 3 41 a)) refl refl
      (normalize-many 6 3 59 a) (normalize-many 6 3 42 a)

    abstract
      sign : (y : π' 58 (S 40)) → fst pre (fst E y) ≡ -π' 65 (fst post (fst F y))
      sign = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong (fst pre) (on-map 57 40 5 g) ∙ Swap.negative-sign g 544 refl
          ∙ cong (-π' 65) (cong (fst post) (sym (on-map 57 40 8 g)))

open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom; -π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SuspensionComposition using (S; raise; iterate; module Post)
open import SuspensionThrough using (split)
open import ThreeByThree using (send; Period)
open import HopfWitnesses using (ν)
open import KappaSeven using (κ₇)
open import KappaStabilization using (stabilizes)
open import KappaTowerFactor using (κ)
open import KappaNuSphere using (κν)
open import KappaNuSquare using (X; κν²; period)
open import TwentyThird using (twenty-three-three)
open import TwentyFourthBottom using (A₄; A₅; E₄; module Given)
open import TwentySixthExact using (A₆; E₅)
import IndexedSuspensions as I
import RightSuspension

import FourteenBinary
import KappaNuSphere
import KappaNuSquare
open IsGroupHom

module By = RightSuspension.Along 19 22 6 (raise 6 3 16 ν)
κ₇ν = fst By.by κ₇
four : fst A₄
four = fst (π'∘∙Hom 23 ν) κ₇ν
five : fst A₅
five = fst E₄ four
six : fst A₆
six = fst E₅ five

private
  module A = GroupTheory X
  module N = SeventeenNuSwap.At ν
  abstract
    first : fst (iterate 20 6 39) κ₇ ≡ κ
    first = I.Classes.unpack 59 45 _ _ (split 20 6 9 30 κ₇)
      ∙ cong (fst (iterate 29 15 30)) stabilizes
      ∙ sym (I.Classes.unpack 59 45 _ _ (I.through 14 0 30 FourteenBinary.κ))

    second : fst (iterate 23 6 39) κ₇ν ≡ κν
    second = By.natural 39 κ₇
      ∙ cong (λ j → ST.map (_∘∙ suspMap 61 j) (fst (iterate 20 6 39) κ₇))
          (sym (I.Maps.unpack 61 58 _ _ (I.combine 6 3 16 39 ν)))
      ∙ cong (fst KappaNuSphere.by-nu) first

    negative : -π' 65 (fst (iterate 23 3 42) four) ≡ κν²
    negative = cong (-π' 65) (Post.natural 23 6 3 ν 42 κ₇ν
        ∙ cong (fst N.post) (I.Classes.unpack 65 48 _ _ (split 23 6 34 8 κ₇ν)))
      ∙ sym (N.sign (fst (iterate 23 6 34) κ₇ν))
      ∙ cong (fst KappaNuSquare.by-nu) (sym (I.Classes.unpack 62 45 _ _
          (split 23 6 34 5 κ₇ν)) ∙ second)

abstract
  fourth : fst (iterate 23 3 42) four ≡ κν²
  fourth = sym (A.invInv (fst (iterate 23 3 42) four)) ∙ cong (-π' 65) negative
    ∙ sym (A.invUniqueL {g = κν²} {h = κν²} period)

  fifth : fst (iterate 24 4 41) five ≡ κν²
  fifth = sym (I.Classes.unpack 65 45 _ _ (split 23 3 1 41 four)) ∙ fourth

  sixth : fst (iterate 25 5 40) six ≡ κν²
  sixth = sym (I.Classes.unpack 65 45 _ _ (split 23 3 2 40 four)) ∙ fourth

  on-four : Period 2 A₄ four
  on-four = Given.two twenty-three-three four

  on-five : Period 2 A₅ five
  on-five = send {n = 2} E₄ four on-four

  on-six : Period 2 A₆ six
  on-six = send {n = 2} E₅ five on-five

  live : ¬ (six ≡ 1π' 26)
  live t = KappaNuSquare.nonzero (sym sixth ∙ cong (fst (iterate 25 5 40)) t
    ∙ pres1 (snd (iterate 25 5 40)))
