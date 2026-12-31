{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSlide where

-- A primitive class on S⁹ in ⟨2,8σ₂,ν₂⟩. Its fourth multiple
-- stabilizes to the marked class μη².

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.TwoPrimaryReadout using (multiply)

private module SixteenOverlap where
  -- Slide the two and the eight separately before raising to the
  -- first stable sphere of the eleventh stem. The common choices
  -- matter here. We make no assertion about the whole first bracket.
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; raise)
  open import HigherStems.ExistingHopfOrders using (third-period; seventh-period)
  open import HigherStems.HopfPrimary using (ν₂; ν; σ₂; σ; ν₂-class; σ₂-class; module WithPeriods)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree; pinchMultiple-class)
  import MooreIncidence
  import HigherStems.Toda as Toda
  import HigherStems.TodaNullVariation as Variation
  import HigherStems.Eleventh as E
  import TodaSlide
  import TodaRaise
  import TodaFourSteps
  open ST using (∣_∣₂)

  Y = π'Gr 19 (S₊∙ 9)
  a = σ₂ 0 ∘∙ degree 15 8
  h = suspMap 17 (ν₂ 10)
  module B = Toda.Bracket (degree 8 2) a h using (Member)
  up = iterate 19 8 4

  private
    module P = WithPeriods third-period seventh-period using (eight-ν₂; sixteen-σ₂)
    two = degree 15 2
    eight = degree 15 8
    last = degree 15 16
    first = σ₂ 0 ∘∙ two
    other = degree 8 2 ∘∙ σ₂ 0
    module Start = Toda.Bracket first eight h using (Candidate; Member; from-null-classes)
    module Replace = Variation.SameLeftClass first other eight h using (member)
    module L = TodaSlide.Left (degree 8 2) (σ₂ 0) eight h using (member)
    module R = TodaSlide.Left (σ₂ 0) two eight h using (middle)
    module T₁ = TodaRaise.Twice 16 (σ₂ 0) h
    module T₂ = TodaRaise.Twice 16 (raise 15 8 2 (σ₂ 0)) (raise 18 15 2 h)
    G = Stem.G 7 0
    H = π'Gr 15 (S₊∙ 16)
    post = π'∘∙Hom 15 (degree 8 2)

    abstract
      commute : ∣ first ∣₂ ≡ ∣ other ∣₂
      commute = source-degree 15 2 (σ₂ 0)
        ∙ sym (MooreIncidence.Action.scale 7 14 (0 , refl) {2} (degree 8 2)
          (pos 2 , refl , sym (pinchMultiple-class 8 2 (idfun∙ _))) ∣ σ₂ 0 ∣₂)

      sixteen : ∣ two ∘∙ eight ∣₂ ≡ ∣ last ∣₂
      sixteen = source-degree 15 8 two
        ∙ cong (pos 8 ℤ[ H ]·_) (sym (pinchMultiple-class 15 2 (idfun∙ _)))
        ∙ sym (multiply H ∣ idfun∙ _ ∣₂ 8 2)
        ∙ pinchMultiple-class 15 16 (idfun∙ _)

      initial : T.∥ Start.Candidate ∥₁
      initial = Start.from-null-classes
        (cong ∣_∣₂ (∘∙-assoc (σ₂ 0) two eight) ∙ cong (ST.map (σ₂ 0 ∘∙_)) sixteen
          ∙ source-degree 15 16 (σ₂ 0) ∙ P.sixteen-σ₂ 0)
        (target-degree (ν₂ 10) 8
          ∙ sym (homPresℤ· (suspMapπ'Hom 17) ∣ ν₂ 10 ∣₂ (pos 8))
          ∙ cong (fst (suspMapπ'Hom 17)) (P.eight-ν₂ 10)
          ∙ IsGroupHom.pres1 (snd (suspMapπ'Hom 17)))

      left : ∣ raise 15 8 4 (σ₂ 0) ∣₂ ≡ ∣ E.left ∣₂
      left = cong (fst (iterate 15 8 4)) (σ₂-class 0)
        ∙ homPresℤ· (iterate 15 8 4) ∣ σ 0 ∣₂ (pos 225) ∙ sym (σ₂-class 4)

      right : ∣ raise 18 15 4 h ∣₂ ≡ ∣ E.right ∣₂
      right = cong (fst (suspMapπ'Hom 21))
        (cong (fst (iterate 17 14 4)) (ν₂-class 10)
          ∙ homPresℤ· (iterate 17 14 4) ∣ ν 10 ∣₂ (pos 9) ∙ sym (ν₂-class 14))

      stable : (x : fst Y) → Start.Member x → E.Bracket.Member (fst up x)
      stable x m = TodaFourSteps.By.send 16 (σ₂ 0) h E.left E.right left right x
        (R.middle last sixteen x m)

  abstract
    common : T.∥ Σ[ x ∈ fst Y ] B.Member x × E.Bracket.Member (fst up x) ∥₁
    common = T.map (λ { (x , m) → x , L.member x (Replace.member commute x m) , stable x m }) initial

open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import MuProduct using (Eleven)
open SixteenOverlap public using (Y; a; h; module B)
open SixteenOverlap using (up; common)
import EleventhStemCandidate as E
import ElevenReversal as R
import ElevenOrderEight as D

private
  module A = GroupStr (snd Eleven)
  abstract
    detects : (c : E.Candidate) → ¬ Period 252 Eleven (fst c)
    detects c z = D.nonzero (sym (R.identity c)
      ∙ sym (A.·IdR _) ∙ cong ((pos 4 ℤ[ Eleven ]· fst c) A.·_) (sym (multiply Eleven (fst c) 31 8
        ∙ cong (pos 31 ℤ[ Eleven ]·_) (E.eight c) ∙ rUnitℤ· Eleven (pos 31)))
      ∙ sym (distrℤ· Eleven (fst c) (pos 4) (pos 248)) ∙ z)

abstract
  exists : T.∥ Σ[ x ∈ fst Y ] B.Member x × (¬ Period 252 Y x) ∥₁
  exists = T.map (λ { (x , m , n) → x , m , λ p →
    detects (fst up x , n) (send {n = 252} up x p) }) common
