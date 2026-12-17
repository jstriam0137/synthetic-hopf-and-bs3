{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordTestSix where

-- The graph calculation for the unit S^5 → Ω²S^7.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso; isEquiv)
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHomK; coHom)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import CohomologyCoordinates using (Coordinates; transport-coordinates; module With)
open import DividedCoordinates using (cup)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose)
import CoefficientShift as Shift
import WordClasses
import WordDiagonal
import WordTransfer
open import WordRange using (_▻_)
import SevenWordPowers as P
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
import JamesWordClasses
private
  module J = JamesWordClasses.At 4
  Words = J.Words
  commute : {A : Type₀} (x y : coHom 6 A) → x ⌣ y ≡ y ⌣ x
  commute {A} x y = gradedComm-⌣ 6 6 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 6 6) refl)
    ∙ transportRefl _

  module F = WordTransfer.On 2
  open F.W using (U; X; module W)
  word = fst W.encode
  connected : isConnected 2 Words
  connected = subst (isConnected 2) (isoToPath (equivToIso W.encode)) (isConnectedSubtr 2 1 F.W.c)
  u : U → coHomK 6
  u = J.linear ∘ word
  letter : (x : S₊ 6) → u (toSusp X x) ≡ T.∣ x ∣ₕ
  letter x = cong J.linear (W.one x) ∙ rUnitₖ 6 _

  module At (m : ℕ) (half : Inverse m 2) (third : Inverse m 3)
    (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
    module R = F.W.At A
    module D = WordDiagonal.On 4 F.letters A
    open R.R.H.C using (H; All)
    open R using (away)

    abstract
      first : Coordinates 6 J.linear (EM∙ A 6)
      first = WordClasses.First.linear A 5 connected J.linear (λ _ _ → refl)

      class12 : Coordinates 12 J.quadratic (EM∙ A 12)
      class12 = WordClasses.Step.raise A 5 4 J.linear J.quadratic (Shift.On.shift 6 4 A (cup 6 6))
        (Shift.On.shifts 6 4 A (cup 6 6)) (λ f w x → With.At.add A 11 f _ _) first

      col12 : isEquiv (H 13)
      col12 = D.At.column 4 u letter (_⌣ₖ_ {n = 6} {m = 6}) (⌣ₖ-0ₖ 6 6) (cup 6 6)
        (λ x y → refl) (J.linear ∘ word) (J.quadratic ∘ word)
        (transport-coordinates W.encode 6 J.linear (EM∙ A 6) first)
        (transport-coordinates W.encode 12 J.quadratic (EM∙ A 12) class12)
        1 m h half (P.Square.Even.twice 4 commute word)

      class18 : Coordinates 18 J.cubic (EM∙ A 18)
      class18 = WordClasses.Step.raise A 5 10 J.quadratic J.cubic (Shift.On.shift 6 10 A (cup 6 12))
        (Shift.On.shifts 6 10 A (cup 6 12)) (λ f w x → With.At.add A 17 f _ _) class12

      col18 : isEquiv (H 19)
      col18 = D.At.column 10 u letter (_⌣ₖ_ {n = 6} {m = 12}) (⌣ₖ-0ₖ 6 12) (cup 6 12)
        (λ x y → refl) (J.quadratic ∘ word) (J.cubic ∘ word)
        (transport-coordinates W.encode 12 J.quadratic (EM∙ A 12) class12)
        (transport-coordinates W.encode 18 J.cubic (EM∙ A 18) class18)
        2 m h third (P.third word)

      all : All 21
      all = R.through
        ▻ away 0 0 4 refl
        ▻ away 0 1 3 refl
        ▻ away 0 2 2 refl
        ▻ away 0 3 1 refl
        ▻ away 0 4 0 refl
        ▻ col12
        ▻ away 1 0 4 refl
        ▻ away 1 1 3 refl
        ▻ away 1 2 2 refl
        ▻ away 1 3 1 refl
        ▻ away 1 4 0 refl
        ▻ col18
        ▻ away 2 0 4 refl
        ▻ away 2 1 3 refl

abstract
  general : (m : ℕ) → Inverse m 2 → Inverse m 3 → F.By.Test m
  general = At.all

  test : F.By.Test 7
  test = general 7 (inverse 7 2 4 1 refl) (inverse 7 3 5 2 refl)
