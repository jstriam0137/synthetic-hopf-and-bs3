{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenOddDouble where

-- Double the quaternionic coordinate before suspending to S⁵.
-- Its extra Whitehead summand disappears, so the double comes
-- from S³ via the relation E²ν′ = 2ν₅. The 5-part then vanishes
-- by comparison with S⁹, without any information about its generators.

open import Cubical.Foundations.Prelude

private module OddDoubleSuspension where
  -- Extend the graph test for the double suspension by the next
  -- three columns. At S⁷ the cubic column in degree 24 intervenes.
  open import Cubical.Foundations.Equiv using (equivToIso; isEquiv)
  open import Cubical.Foundations.Isomorphism using (isoToPath)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ; module PlusBis)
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
  open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
  open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
  open import MultipleLift using (Divides)
  import WordTest
  import WordTestSix
  import WordTestEight
  import JamesTripleProduct

  module Range (g r : ℕ) where
    module F = WordTransfer.On g using (module S; module W)

    module W = F.W using (module At; c)
    module By (m : ℕ) where
      module V = F.S.At m r using (E; transfer)
      Test : Type₁
      Test = (A : AbGroup ℓ-zero) → Killed m (AbGroup→Group A) →
        W.At.R.H.C.All A (9 + r)
      abstract
        transfer : Test → Divides m V.E
        transfer t = V.transfer λ A h → isEquiv→isEmbedding
          (WordTest.On.restriction F.S.X W.c A (5 + r)
            (W.At.R.H.promote A (9 + r) (t A h)))

  module Five = Range 2 15 using (module By; module W)
  module Seven = Range 4 17 using (module By)
  private
    module J = JamesWordClasses.At 6 using (Words; cubic; linear; quadratic)
    Words = J.Words

    module F = WordTransfer.On 4 using (module W; letters)
    open F.W using (U; X; module W)
    word = fst W.encode
    connected : isConnected 2 Words
    connected = subst (isConnected 2) (isoToPath (equivToIso W.encode)) (isConnectedSubtr 2 1 F.W.c)
    u : U → coHomK 8
    u = J.linear ∘ word
    letter : (x : S₊ 8) → u (toSusp X x) ≡ T.∣ x ∣ₕ
    letter x = cong J.linear (W.one x) ∙ rUnitₖ 8 _

    module At (m : ℕ) (half : Inverse m 2) (third : Inverse m 3)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module R = F.W.At A
      module D = WordDiagonal.On 6 F.letters A using (module At)
      open R.R.H.C using (H; All)
      open R using (away)

      abstract
        first : Coordinates 8 J.linear (EM∙ A 8)
        first = WordClasses.First.linear A 7 connected J.linear (λ _ _ → refl)

        class16 : Coordinates 16 J.quadratic (EM∙ A 16)
        class16 = WordClasses.Step.raise A 7 6 J.linear J.quadratic (Shift.On.shift 8 6 A (cup 8 8))
          (Shift.On.shifts 8 6 A (cup 8 8)) (λ f w x → With.At.add A 15 f _ _) first

        commute : {B : Type₀} (x y : coHom 8 B) → x ⌣ y ≡ y ⌣ x
        commute {B} x y = gradedComm-⌣ 8 8 x y
          ∙ cong (λ p → subst (λ n → coHom n B) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 8 8) refl)
          ∙ transportRefl _

        class24 : Coordinates 24 J.cubic (EM∙ A 24)
        class24 = WordClasses.Step.raise A 7 14 J.quadratic J.cubic (Shift.On.shift 8 14 A (cup 8 16))
          (Shift.On.shifts 8 14 A (cup 8 16)) (λ f w x → With.At.add A 23 f _ _) class16

        col24 : isEquiv (H 25)
        col24 = D.At.column 14 u letter (_⌣ₖ_ {n = 8} {m = 16}) (⌣ₖ-0ₖ 8 16) (cup 8 16)
          (λ x y → refl) (J.quadratic ∘ word) (J.cubic ∘ word)
          (transport-coordinates W.encode 16 J.quadratic (EM∙ A 16) class16)
          (transport-coordinates W.encode 24 J.cubic (EM∙ A 24) class24)
          2 m h third (JamesTripleProduct.At.Even.third 6 commute word)

        all : All 26
        all = WordTestEight.general m half A h
          ▻ away 1 6 0 refl
          ▻ col24
          ▻ away 2 0 6 refl

  module Units (m : ℕ) (half : Inverse m 2) (third : Inverse m 3) where
    abstract
      test : Five.By.Test m
      test A h = WordTestSix.general m half third A h
          ▻ F₅.away 2 2 2 refl
          ▻ F₅.away 2 3 1 refl
          ▻ F₅.away 2 4 0 refl
        where module F₅ = Five.W.At A

      five : Divides m (Five.By.V.E m)
      five = Five.By.transfer m test

      seven : Divides m (Seven.By.V.E m)
      seven = Seven.By.transfer m (At.all m half third)

open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate; raise; module Post)
open import PrimaryFactor using (d; equation)
open import StemSeven.FourthStem using (q)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfKernel.Brunerie using (module Quaternionic)
open import UnstableClient using (quaternionic)
open import FourteenthDescent using (A₉; rise)
open import MultipleLift using (module By; Divides)
open import TorsionDrop using (Bound)
open import FourteenthFromFive using (triple)

import ElevenStability as Eleven
import StemSeven.EtaPre as Pre
import NineNu
import ElevenHighKernel as High
import ElevenSevenKernel as Kernel
import FourteenThirdIntegral as I
import FourteenthFiveDescent
import FourteenthSixDescent
import FourteenthKernel
open S using (∣_∣₂)
open IsGroupHom

A₃ = π'Gr 16 (S₊∙ 3)
A₄ = π'Gr 17 (S₊∙ 4)
A₅ = π'Gr 18 (S₊∙ 5)
A₆ = π'Gr 19 (S₊∙ 6)
A₇ = π'Gr 20 (S₊∙ 7)
E₄ = iterate 17 3 1
E₅ = iterate 18 4 1
E₆ = iterate 19 5 1
E² = iterate 16 2 2
E⁴ = iterate 18 4 4

private
  module A = GroupStr (snd A₅)
  module B = GroupStr (snd A₃)
  twice = Torsion.scale A₅ (π'-comm 17 {A = S₊∙ 5}) 2
  C = π'Gr 15 (S₊∙ 5)
  H = π'Gr 17 (S₊∙ 7)
  from-five = iterate 15 4 2
  from-seven = iterate 17 6 6
  by-ν = compGroupHom (iterate 17 6 1) (π'∘∙Hom 18 (raise 6 3 1 q))
  after : π' 6 (S₊∙ 3) → GroupHom C A₃
  after = S.rec isSetGroupHom λ a → compGroupHom (iterate 15 4 1) (π'∘∙Hom 16 a)

  module With (g : S₊∙ 16 →∙ S₊∙ 5) where
    pre = Pre.With.At.by (raise 15 4 2 g) (S₊∙ 5)
    abstract
      moves : (a : π' 6 (S₊∙ 3)) → fst E² (fst (after a) ∣ g ∣₂) ≡
        fst pre (fst (iterate 5 2 2) a)
      moves = S.elim (λ _ → S.isSetPathImplicit) λ u →
        Post.natural 16 5 2 u 2 ∣ raise 15 4 1 g ∣₂

      compare : fst E² (fst (after d) ∣ g ∣₂) ≡ fst twice (fst by-ν (fst from-five ∣ g ∣₂))
      compare = moves d ∙ cong (fst pre) equation ∙ homPresℤ· pre (fst Quaternionic.E ∣ q ∣₂) (pos 2)

  abstract
    compare : (y : fst C) → fst E² (fst (after d) y) ≡ fst twice (fst by-ν (fst from-five y))
    compare = S.elim (λ _ → S.isSetPathImplicit) With.compare

    small : (x : fst H) → isInKer from-seven x → Period 2 H x
    small x e = Kernel.injective _
      (homPresℤ· Kernel.double x (pos 2) ∙ T.rec (S.squash₂ _ _) (Sum.rec
        (λ t → cong (pos 2 ℤ[ High.A₉ ]·_) t ∙ rUnitℤ· High.A₉ (pos 2))
        (λ t → cong (pos 2 ℤ[ High.A₉ ]·_) t ∙ NineNu.order)) (NineNu.kernel _ e))

    top : (x : fst H) → isInIm E² (fst twice (fst by-ν x))
    top x = T.map (λ { (v , t) → fst (after d) v , compare v
      ∙ sym (homPresℤ· by-ν (fst from-five v) (pos 2)) ∙ cong (fst by-ν) t ∙ homPresℤ· by-ν x (pos 2) })
      (TorsionDrop.through from-five from-seven 2 Eleven.onto small (π'-comm 16 {A = S₊∙ 7}) x)

    coords : (x : fst H) (y : fst A₃) →
      fst E₄ (fst (fst (quaternionic 16)) (x , y)) ≡ fst by-ν x A.· fst E² y
    coords x y = pres· (snd E₄) (fst (π'∘∙Hom 17 q) x) (fst (iterate 16 2 1) y)
      ∙ cong (A._· fst E² y) (Post.natural 17 6 3 q 1 x)

abstract
  double : (v : fst A₄) → isInIm E² (pos 2 ℤ[ A₅ ]· fst E₄ v)
  double v = T.map (λ { (u , t) → u B.· (pos 2 ℤ[ A₃ ]· y) ,
    pres· (snd E²) u (pos 2 ℤ[ A₃ ]· y) ∙ cong₂ A._·_ t (homPresℤ· E² y (pos 2))
    ∙ sym (pres· (snd twice) (fst by-ν x) (fst E² y))
    ∙ cong (fst twice) (sym (coords x y) ∙ cong (fst E₄) (secEq (fst (quaternionic 16)) v)) })
    (top x)
    where
    x : fst H
    x = fst (invEq (fst (quaternionic 16)) v)
    y : fst A₃
    y = snd (invEq (fst (quaternionic 16)) v)

  descend : (x : fst A₅) → isInIm E² (pos 6 ℤ[ A₅ ]· x)
  descend x = T.rec T.squash₁ (λ { (v , t) → T.map
    (λ { (u , r) → u , r ∙ cong (pos 2 ℤ[ A₅ ]·_) t ∙ sym (multiply A₅ x 2 3) })
    (double v) }) (triple x)

  upper : Bound 180 A₅
  upper = TorsionDrop.raise E² 30 6 I.exponent descend

  division : Divides 5 E⁴
  division = By.compose 5 (iterate 18 4 2) (iterate 20 6 2) V.five V.seven
    where module V = OddDoubleSuspension.Units 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl)

module Stable (order : Bound 2 FourteenthDescent.Stable) where
  abstract
    nine : Bound 64 A₉
    nine x = multiply A₉ x 32 2 ∙ FourteenthKernel.kernel _
      (homPresℤ· rise x (pos 2) ∙ order (fst rise x))

    five : Bound 36 A₅
    five = TorsionDrop.remove E⁴ 5 36 64 (inverse 5 64 4 51 refl)
      (inverse 5 36 1 7 refl) division nine upper

    six : Bound 72 A₆
    six = TorsionDrop.raise E₅ 36 2 five FourteenthFiveDescent.doubled

    seven : Bound 432 A₇
    seven = TorsionDrop.raise E₆ 72 6 six FourteenthSixDescent.six
