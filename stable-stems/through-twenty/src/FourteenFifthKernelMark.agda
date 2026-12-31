{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenFifthKernelMark where

-- The lift η₇σ₈ν₁₅ of the signed Whitehead product w₉ν₁₇ is
-- indivisible by two. Its quaternionic image survives one suspension,
-- then dies because the fourth stable stem vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Vanishing using (fourth-stem)
open import StableStems.Third using (third-stem-at-one)
open import BS3OctonionicProjection using (projection)
open import LowProducts using (η; ν; module StableRight)
open import StemSeven.FourthStem using (q)
open import SuspensionComposition using (iterate; module Post)
open import ElevenHighKernel using (A₉; module N)
open import NineNu using (wν; separate; module C)
open import EleventhDescent using (twice-seven)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import FourteenOddDouble using (A₅; E₄)
open import FourteenthFiveDescent using (E₅)
import CriticalSuspension as CS
import NineWhitehead as W
import FourteenFifthBinary as B
import ParityHalving
open IsGroupHom
open S using (∣_∣₂)

a : S₊∙ 18 →∙ S₊∙ 7
a = (η 4 ∘∙ projection) ∘∙ ν 10

private
  module A = GroupStr (snd A₉)
  module R = GroupStr (snd CS.Square.G)
  module P = B.P
  module L = ParityHalving.At (ChosenCharts.C 2) 251
  pre = StableRight.precompose 3 12 (ν 12) (S₊∙ 9)
  next = iterate 17 6 2
  chart = All.eighteen-seven complete
  top = π'∘∙Hom 17 q
  x = fst top ∣ a ∣₂
  v = invEq (fst chart) ∣ a ∣₂

  abstract
    zero : isInKer pre CS.Lifts.ση
    zero = cong ∣_∣₂ (∘∙-assoc (σ 0) (η 13) (ν 12))
      ∙ cong (fst (π'∘∙Hom 19 (σ 0)))
        (isContr→isProp (fourth-stem 10) ∣ η 13 ∘∙ ν 12 ∣₂ (1π' 20))
      ∙ pres1 (snd (π'∘∙Hom 19 (σ 0)))

    formula : wν ≡ A.inv (fst next ∣ a ∣₂)
    formula = cong (fst N.attaching) (third-stem-at-one 12)
      ∙ cong (fst pre) (sym W.square) ∙ pres· (snd pre) CS.Lifts.ση (R.inv W.ησ)
      ∙ cong (A._· fst pre (R.inv W.ησ)) zero ∙ A.·IdL _ ∙ presinv (snd pre) W.ησ
      ∙ cong A.inv (sym (Post.natural 17 14 6 (η 4 ∘∙ projection) 2 ∣ ν 10 ∣₂ ∙ cong (fst pre) W.desuspend))

    odd : ¬ isInKer P.reduce v
    odd p = T.rec Empty.isProp⊥ (λ { (z , r) → separate T.∣ GroupStr.inv (snd EleventhDescent.A) z ,
      presinv (snd NineNu.from-five) z ∙ cong A.inv (cong (fst next) (r ∙ high)) ∙ sym formula ∣₁ })
      (twice-seven (fst (fst chart) (fst m)))
      where
      m : Σ[ w ∈ fst P.Whole ] pos 2 ℤ[ P.Whole ]· w ≡ v
      m = L.half v p
      high : pos 2 ℤ[ EleventhDescent.C ]· fst (fst chart) (fst m) ≡ ∣ a ∣₂
      high = sym (homPresℤ· (GroupEquiv→GroupHom chart) (fst m) (pos 2))
        ∙ cong (fst (fst chart)) (snd m) ∙ secEq (fst chart) ∣ a ∣₂

    dies : isInKer E₅ (fst E₄ x)
    dies = cong ∣_∣₂ (cong (suspMap 18) (cong (suspMap 17)
        (cong (q ∘∙_) (∘∙-assoc (η 4) projection (ν 10))
        ∙ sym (∘∙-assoc q (η 4) (projection ∘∙ ν 10)))))
      ∙ Post.natural 17 7 3 (q ∘∙ η 4) 2 ∣ projection ∘∙ ν 10 ∣₂
      ∙ cong (S.map (_∘∙ suspMap 18 (suspMap 17 (projection ∘∙ ν 10))))
          (isContr→isProp (fourth-stem 0) ∣ suspMap 8 (suspMap 7 (q ∘∙ η 4)) ∣₂ (1π' 10))
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

module Bit = B.Bit
mark = fst B.map v
include : GroupHom Bit.group A₅
include = fst , makeIsGroupHom λ _ _ → refl
up = compGroupHom include E₅

abstract
  nonzero : ¬ (mark ≡ GroupStr.1g (snd Bit.group))
  nonzero p = odd (sym (retEq (fst B.binary) (fst P.reduce v))
    ∙ cong (invEq (fst B.binary)) (sym (B.Mark.formula v) ∙ p ∙ sym (pres1 (snd B.binary)))
    ∙ retEq (fst B.binary) _)

  killed : isInKer up mark
  killed = homPresℤ· E₅ (fst E₄ (fst top (fst (fst chart) v))) (pos 15)
    ∙ cong (pos 15 ℤ[ FourteenthFiveDescent.A ]·_)
      (cong (fst (compGroupHom top (compGroupHom E₄ E₅))) (secEq (fst chart) ∣ a ∣₂) ∙ dies)
    ∙ rUnitℤ· FourteenthFiveDescent.A (pos 15)
