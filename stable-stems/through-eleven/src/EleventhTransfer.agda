{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhTransfer where

private
  module WordTestTwelve where
    -- The graph calculation for the unit S^11 → Ω²S^13.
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
      module J = JamesWordClasses.At 10
      Words = J.Words

      module F = WordTransfer.On 8
      open F.W using (U; X; module W)
      word = fst W.encode
      connected : isConnected 2 Words
      connected = subst (isConnected 2) (isoToPath (equivToIso W.encode)) (isConnectedSubtr 2 1 F.W.c)
      u : U → coHomK 12
      u = J.linear ∘ word
      letter : (x : S₊ 12) → u (toSusp X x) ≡ T.∣ x ∣ₕ
      letter x = cong J.linear (W.one x) ∙ rUnitₖ 12 _

      module At (m : ℕ) (half : Inverse m 2)
        (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
        module R = F.W.At A
        module D = WordDiagonal.On 10 F.letters A
        open R.R.H.C using (H; All)
        open R using (away)

        abstract
          first : Coordinates 12 J.linear (EM∙ A 12)
          first = WordClasses.First.linear A 11 connected J.linear (λ _ _ → refl)

          class24 : Coordinates 24 J.quadratic (EM∙ A 24)
          class24 = WordClasses.Step.raise A 11 10 J.linear J.quadratic (Shift.On.shift 12 10 A (cup 12 12))
            (Shift.On.shifts 12 10 A (cup 12 12)) (λ f w x → With.At.add A 23 f _ _) first

          col24 : isEquiv (H 25)
          col24 = D.At.column 10 u letter (_⌣ₖ_ {n = 12} {m = 12}) (⌣ₖ-0ₖ 12 12) (cup 12 12)
            (λ x y → refl) (J.linear ∘ word) (J.quadratic ∘ word)
            (transport-coordinates W.encode 12 J.linear (EM∙ A 12) first)
            (transport-coordinates W.encode 24 J.quadratic (EM∙ A 24) class24)
            1 m h half (P.square₁₂ word)

          all : All 27
          all = R.through
            ▻ away 0 0 10 refl
            ▻ away 0 1 9 refl
            ▻ away 0 2 8 refl
            ▻ away 0 3 7 refl
            ▻ away 0 4 6 refl
            ▻ away 0 5 5 refl
            ▻ away 0 6 4 refl
            ▻ away 0 7 3 refl
            ▻ away 0 8 2 refl
            ▻ away 0 9 1 refl
            ▻ away 0 10 0 refl
            ▻ col24
            ▻ away 1 0 10 refl
            ▻ away 1 1 9 refl

    abstract
      general : (m : ℕ) → Inverse m 2 → F.By.Test m
      general = At.all

      test : F.By.Test 7
      test = general 7 (inverse 7 2 4 1 refl)

-- Compatible division along the full stabilization
-- π₁₄(S³) → π₂₄(S¹³), through each intermediate odd sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import StemSeven.TorsionTransfer using (Inverse; inverse)
open import MultipleLift using (Divides; module By)
open import SuspensionComposition using (iterate)
import WordTransfer
import WordTestFour
import WordTestSix
import WordTestEight
import WordTestTen

private
  module A = WordTransfer.On.By 0 7
  module B = WordTransfer.On.By 2 7
  module C = WordTransfer.On.By 4 7
  module D = WordTransfer.On.By 6 7
  module E = WordTransfer.On.By 8 7

abstract
  three : Divides 7 (iterate 13 2 2)
  three = A.transfer WordTestFour.test

  five : Divides 7 (iterate 15 4 2)
  five = B.transfer WordTestSix.test

  middle : Divides 7 (iterate 17 6 2)
  middle = C.transfer WordTestEight.test

  nine : Divides 7 (iterate 19 8 2)
  nine = D.transfer WordTestTen.test

  eleven : Divides 7 (iterate 21 10 2)
  eleven = E.transfer WordTestTwelve.test

  seven : Divides 7 (iterate 13 2 10)
  seven = By.compose 7 (iterate 13 2 8) (iterate 21 10 2)
    (By.compose 7 (iterate 13 2 6) (iterate 19 8 2)
      (By.compose 7 (iterate 13 2 4) (iterate 17 6 2)
        (By.compose 7 (iterate 13 2 2) (iterate 15 4 2) three five) middle) nine) eleven

-- Above S⁷ only the divided square occurs, so all odd exponents
-- are allowed. The two lower stages also need division by three.
abstract
  from-seven : (m : ℕ) → Inverse m 2 → Divides m (iterate 17 6 6)
  from-seven m h = By.compose m (iterate 17 6 4) (iterate 21 10 2)
    (By.compose m (iterate 17 6 2) (iterate 19 8 2)
      (WordTransfer.On.By.transfer 4 m (WordTestEight.general m h))
      (WordTransfer.On.By.transfer 6 m (WordTestTen.general m h)))
    (WordTransfer.On.By.transfer 8 m (WordTestTwelve.general m h))

  from-three : (m : ℕ) → Inverse m 2 → Inverse m 3 → Divides m (iterate 13 2 10)
  from-three m h t = By.compose m (iterate 13 2 4) (iterate 17 6 6)
    (By.compose m (iterate 13 2 2) (iterate 15 4 2)
      (WordTransfer.On.By.transfer 0 m (WordTestFour.general m h t))
      (WordTransfer.On.By.transfer 2 m (WordTestSix.general m h t)))
    (from-seven m h)

  at-five : Divides 5 (iterate 13 2 10)
  at-five = from-three 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl)

  at-three : Divides 3 (iterate 17 6 6)
  at-three = from-seven 3 (inverse 3 2 2 1 refl)
