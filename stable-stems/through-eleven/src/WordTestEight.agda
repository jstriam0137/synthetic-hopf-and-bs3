{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordTestEight where

-- The graph calculation for the unit S^7 → Ω²S^9.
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
import JamesWordClasses
private
  module J = JamesWordClasses.At 6
  Words = J.Words

  module F = WordTransfer.On 4
  open F.W using (U; X; module W)
  word = fst W.encode
  connected : isConnected 2 Words
  connected = subst (isConnected 2) (isoToPath (equivToIso W.encode)) (isConnectedSubtr 2 1 F.W.c)
  u : U → coHomK 8
  u = J.linear ∘ word
  letter : (x : S₊ 8) → u (toSusp X x) ≡ T.∣ x ∣ₕ
  letter x = cong J.linear (W.one x) ∙ rUnitₖ 8 _

  module At (m : ℕ) (half : Inverse m 2)
    (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
    module R = F.W.At A
    module D = WordDiagonal.On 6 F.letters A
    open R.R.H.C using (H; All)
    open R using (away)

    abstract
      first : Coordinates 8 J.linear (EM∙ A 8)
      first = WordClasses.First.linear A 7 connected J.linear (λ _ _ → refl)

      class16 : Coordinates 16 J.quadratic (EM∙ A 16)
      class16 = WordClasses.Step.raise A 7 6 J.linear J.quadratic (Shift.On.shift 8 6 A (cup 8 8))
        (Shift.On.shifts 8 6 A (cup 8 8)) (λ f w x → With.At.add A 15 f _ _) first

      col16 : isEquiv (H 17)
      col16 = D.At.column 6 u letter (_⌣ₖ_ {n = 8} {m = 8}) (⌣ₖ-0ₖ 8 8) (cup 8 8)
        (λ x y → refl) (J.linear ∘ word) (J.quadratic ∘ word)
        (transport-coordinates W.encode 8 J.linear (EM∙ A 8) first)
        (transport-coordinates W.encode 16 J.quadratic (EM∙ A 16) class16)
        1 m h half (P.square₈ word)

      all : All 23
      all = R.through
        ▻ away 0 0 6 refl
        ▻ away 0 1 5 refl
        ▻ away 0 2 4 refl
        ▻ away 0 3 3 refl
        ▻ away 0 4 2 refl
        ▻ away 0 5 1 refl
        ▻ away 0 6 0 refl
        ▻ col16
        ▻ away 1 0 6 refl
        ▻ away 1 1 5 refl
        ▻ away 1 2 4 refl
        ▻ away 1 3 3 refl
        ▻ away 1 4 2 refl
        ▻ away 1 5 1 refl

abstract
  general : (m : ℕ) → Inverse m 2 → F.By.Test m
  general = At.all

  test : F.By.Test 7
  test = general 7 (inverse 7 2 4 1 refl)
