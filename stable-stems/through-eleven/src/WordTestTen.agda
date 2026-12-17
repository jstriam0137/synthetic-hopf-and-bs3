{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordTestTen where

-- The graph calculation for the unit S^9 → Ω²S^11.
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
  module J = JamesWordClasses.At 8
  Words = J.Words

  module F = WordTransfer.On 6
  open F.W using (U; X; module W)
  word = fst W.encode
  connected : isConnected 2 Words
  connected = subst (isConnected 2) (isoToPath (equivToIso W.encode)) (isConnectedSubtr 2 1 F.W.c)
  u : U → coHomK 10
  u = J.linear ∘ word
  letter : (x : S₊ 10) → u (toSusp X x) ≡ T.∣ x ∣ₕ
  letter x = cong J.linear (W.one x) ∙ rUnitₖ 10 _

  module At (m : ℕ) (half : Inverse m 2)
    (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
    module R = F.W.At A
    module D = WordDiagonal.On 8 F.letters A
    open R.R.H.C using (H; All)
    open R using (away)

    abstract
      first : Coordinates 10 J.linear (EM∙ A 10)
      first = WordClasses.First.linear A 9 connected J.linear (λ _ _ → refl)

      class20 : Coordinates 20 J.quadratic (EM∙ A 20)
      class20 = WordClasses.Step.raise A 9 8 J.linear J.quadratic (Shift.On.shift 10 8 A (cup 10 10))
        (Shift.On.shifts 10 8 A (cup 10 10)) (λ f w x → With.At.add A 19 f _ _) first

      col20 : isEquiv (H 21)
      col20 = D.At.column 8 u letter (_⌣ₖ_ {n = 10} {m = 10}) (⌣ₖ-0ₖ 10 10) (cup 10 10)
        (λ x y → refl) (J.linear ∘ word) (J.quadratic ∘ word)
        (transport-coordinates W.encode 10 J.linear (EM∙ A 10) first)
        (transport-coordinates W.encode 20 J.quadratic (EM∙ A 20) class20)
        1 m h half (P.square₁₀ word)

      all : All 25
      all = R.through
        ▻ away 0 0 8 refl
        ▻ away 0 1 7 refl
        ▻ away 0 2 6 refl
        ▻ away 0 3 5 refl
        ▻ away 0 4 4 refl
        ▻ away 0 5 3 refl
        ▻ away 0 6 2 refl
        ▻ away 0 7 1 refl
        ▻ away 0 8 0 refl
        ▻ col20
        ▻ away 1 0 8 refl
        ▻ away 1 1 7 refl
        ▻ away 1 2 6 refl
        ▻ away 1 3 5 refl

abstract
  general : (m : ℕ) → Inverse m 2 → F.By.Test m
  general = At.all

  test : F.By.Test 7
  test = general 7 (inverse 7 2 4 1 refl)
