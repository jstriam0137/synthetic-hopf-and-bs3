{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordTestFour where

-- The graph calculation for the unit S^3 → Ω²S^5.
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
import EvenWordSquare
import FourthWordPower as Four
private
  module J = EvenWordSquare.Four
  module Square = J.Even EvenWordSquare.commute₄
  Words = J.W

  module F = WordTransfer.On 0
  open F.W using (U; X; module W)
  word = fst W.encode
  connected : isConnected 2 Words
  connected = subst (isConnected 2) (isoToPath (equivToIso W.encode)) (isConnectedSubtr 2 1 F.W.c)
  u : U → coHomK 4
  u = J.linear ∘ word
  letter : (x : S₊ 4) → u (toSusp X x) ≡ T.∣ x ∣ₕ
  letter x = cong J.linear (W.one x) ∙ rUnitₖ 4 _

  module At (m : ℕ) (half : Inverse m 2) (third : Inverse m 3)
    (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
    module R = F.W.At A
    module D = WordDiagonal.On 2 F.letters A
    open R.R.H.C using (H; All)
    open R using (away)

    abstract
      first : Coordinates 4 J.linear (EM∙ A 4)
      first = WordClasses.First.linear A 3 connected J.linear (λ _ _ → refl)

      class8 : Coordinates 8 J.quadratic (EM∙ A 8)
      class8 = WordClasses.Step.raise A 3 2 J.linear J.quadratic (Shift.On.shift 4 2 A (cup 4 4))
        (Shift.On.shifts 4 2 A (cup 4 4)) (λ f w x → With.At.add A 7 f _ _) first

      col8 : isEquiv (H 9)
      col8 = D.At.column 2 u letter (_⌣ₖ_ {n = 4} {m = 4}) (⌣ₖ-0ₖ 4 4) (cup 4 4)
        (λ x y → refl) (J.linear ∘ word) (J.quadratic ∘ word)
        (transport-coordinates W.encode 4 J.linear (EM∙ A 4) first)
        (transport-coordinates W.encode 8 J.quadratic (EM∙ A 8) class8)
        1 m h half (Square.square word)

      class12 : Coordinates 12 Four.cubic (EM∙ A 12)
      class12 = WordClasses.Step.raise A 3 6 J.quadratic Four.cubic (Shift.On.shift 4 6 A (cup 4 8))
        (Shift.On.shifts 4 6 A (cup 4 8)) (λ f w x → With.At.add A 11 f _ _) class8

      col12 : isEquiv (H 13)
      col12 = D.At.column 6 u letter (_⌣ₖ_ {n = 4} {m = 8}) (⌣ₖ-0ₖ 4 8) (cup 4 8)
        (λ x y → refl) (J.quadratic ∘ word) (Four.cubic ∘ word)
        (transport-coordinates W.encode 8 J.quadratic (EM∙ A 8) class8)
        (transport-coordinates W.encode 12 Four.cubic (EM∙ A 12) class12)
        2 m h third (Four.third word)

      class16 : Coordinates 16 Four.quartic (EM∙ A 16)
      class16 = WordClasses.Step.raise A 3 10 Four.cubic Four.quartic (Shift.On.shift 4 10 A (cup 4 12))
        (Shift.On.shifts 4 10 A (cup 4 12)) (λ f w x → With.At.add A 15 f _ _) class12

      col16 : isEquiv (H 17)
      col16 = D.At.column 10 u letter (_⌣ₖ_ {n = 4} {m = 12}) (⌣ₖ-0ₖ 4 12) (cup 4 12)
        (λ x y → refl) (Four.cubic ∘ word) (Four.quartic ∘ word)
        (transport-coordinates W.encode 12 Four.cubic (EM∙ A 12) class12)
        (transport-coordinates W.encode 16 Four.quartic (EM∙ A 16) class16)
        3 m h (compose {m = 2} {n = 2} half half) (Four.fourth word)

      all : All 19
      all = R.through
        ▻ away 0 0 2 refl
        ▻ away 0 1 1 refl
        ▻ away 0 2 0 refl
        ▻ col8
        ▻ away 1 0 2 refl
        ▻ away 1 1 1 refl
        ▻ away 1 2 0 refl
        ▻ col12
        ▻ away 2 0 2 refl
        ▻ away 2 1 1 refl
        ▻ away 2 2 0 refl
        ▻ col16
        ▻ away 3 0 2 refl
        ▻ away 3 1 1 refl

abstract
  general : (m : ℕ) → Inverse m 2 → Inverse m 3 → F.By.Test m
  general = At.all

  test : F.By.Test 7
  test = general 7 (inverse 7 2 4 1 refl) (inverse 7 3 5 2 refl)
