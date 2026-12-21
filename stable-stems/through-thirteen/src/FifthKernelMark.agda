{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthKernelMark where

-- μ₃ is selected by the marked chart of the ninth stem. The
-- potential kernel generator on S⁵ is ν₅ η₈ E⁶μ₃.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import StemSeven.FourthStem using (q)
open import StableStems.Vanishing using (fourth-stem)
open import SuspensionComposition using (raise; module Post)
open import ThreeByThree using (send; Period)
open import ThirteenFive using (A)
open import FifthBoundaryBinary using (E₅)
open import FifthDoubleImage using (post)
open import SeventhDetection using (B; lifted; two)
open import JamesMuPoint using (m)
open import JamesMuInput using (choice)
open import MuClassification using (K; module Charts)
open import NineGeometricKernel using (b)
open import TenthComplete using (odd)
import FifthBinaryImage
import RimSeventeen as R
import TenthChoices
open IsGroupHom
open S using (∣_∣₂)

a : fst A
a = fst post (fst lifted m)

private
  module X = GroupStr (snd R.B)
  u v : fst K
  u = (1 , tt) , (0 , tt)
  v = (0 , tt) , (1 , tt)
  source = Charts.twelve-three choice
  e = fst source

  abstract
    live : ¬ (m ≡ 1π' 12)
    live p = snotz (cong (λ w → fst (snd w))
      (sym (retEq e v) ∙ cong (invEq e) (p ∙ sym (pres1 (snd source))) ∙ retEq e ((0 , tt) , (0 , tt))))

    other : ¬ (m ≡ b)
    other p = snotz (cong (λ w → fst (snd w))
      (sym (retEq e v) ∙ cong (invEq e) (p ∙ sym (Charts.mark choice)) ∙ retEq e u))

  module U = TenthChoices.AtSeven.With m live other
  module V = FifthBinaryImage.At U.seventeen-seven
  ν₆ = raise 6 3 2 q
  η₉ = raise 2 1 7 HopfMap

  abstract
    mark : V.b ≡ a
    mark = cong (fst post) (X.·IdL _
      ∙ cong₂ X._·_ (X.·IdR (fst lifted m)) (cong fst (pres1 (snd odd))) ∙ X.·IdR _)

    zero : (x : fst B) → isInKer E₅ (fst post (fst lifted x))
    zero = S.elim (λ _ → S.isSetPathImplicit) λ g →
      Post.natural 16 6 3 q 2 ∣ raise 11 1 5 (HopfMap ∘∙ g) ∣₂
        ∙ cong (fst (π'∘∙Hom 18 ν₆)) (Post.natural 11 2 1 HopfMap 7 ∣ g ∣₂)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc ν₆ η₉ (raise 11 2 7 g)))
        ∙ cong (S.map (_∘∙ raise 11 2 7 g))
          (isContr→isProp (fourth-stem 0) ∣ ν₆ ∘∙ η₉ ∣₂ (1π' 10))
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

abstract
  killed : isInKer E₅ a
  killed = zero m

  period : Period 2 A a
  period = send {n = 2} post (fst lifted m) (two m)

  kernel : (x : fst A) → isInKer E₅ x → T.∥ (x ≡ 1π' 18) ⊎ (x ≡ a) ∥₁
  kernel x p = T.map (Sum.map (λ z → z) (λ z → z ∙ mark)) (V.kernel x p)
