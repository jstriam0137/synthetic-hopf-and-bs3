{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesOddLower where

-- The two tests below imply nontriviality of the odd summand.
-- Neither test presupposes a choice of stable generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.SetTruncation as ST using ()
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import TenthSuspensions using (A; from-nine)
open import TenthDescent using (to-seven; E₅; E₆)
open import TenthImage using (E₄; from-four)
open import FiveImage using (Fibre; read; q)
open import JamesRelativeAxis using (w; lifts)
open import JamesAxisSeparation using (eight; separated)
import TenthOddCriterion as Odd
import OddTenth
import StableLower
import CyclicTests
import FifthInjection
import SixthExponent

K = kerGroup E₆
Small = Bound 3 (fst K)

private
  open IsGroupHom
  module G = GroupStr (snd (A 7))
  module H = GroupStr (snd (A 6))
  module U = GroupStr (snd (A 5))
  module V = GroupStr (snd K)
  module Three = OddTenth.Odd 1

Detected : fst (A 5) → Type₀
Detected t = ¬ (pos 8 ℤ[ A 7 ]· fst to-seven t ≡ G.1g)

abstract
  -- In particular π₁₅(S⁵) and π₁₆(S⁶) have exponent dividing 72.
  triple-kernel : (x : fst (A 5)) → isInKer to-seven x → pos 3 ℤ[ A 5 ]· x ≡ U.1g
  triple-kernel x p = FifthInjection.injective _
    (homPresℤ· E₅ x (pos 3) ∙ SixthExponent.annihilate (fst E₅ x) p)

  period : (x : fst (A 5)) → pos 72 ℤ[ A 5 ]· x ≡ U.1g
  period x = multiply (A 5) x 3 24 ∙ triple-kernel _
    (homPresℤ· to-seven x (pos 24) ∙ Odd.period (fst to-seven x))

  from-twenty-four : (t : fst (A 5)) → ¬ (pos 24 ℤ[ A 5 ]· t ≡ U.1g) → Detected t
  from-twenty-four t nz p = nz (multiply (A 5) t 3 8 ∙ triple-kernel _
    (homPresℤ· to-seven t (pos 8) ∙ p))

  -- The odd part of every bottom class dies already on S⁷.
  bottom : (t : fst (A 5)) → isInIm E₄ (eight t) → isInKer to-seven (eight t)
  bottom t im = Three.reflect y three
    (cong (fst OddTenth.stable) (sym (snd (inverse 3 4 1 1 refl) (A 7) y three))
      ∙ cong (fst OddTenth.stable) (G.·IdR _)
      ∙ homPresℤ· OddTenth.stable y (pos 4)
      ∙ T.rec (ST.squash₂ _ _) (λ { (v , e) →
          cong (λ z → pos 4 ℤ[ A 12 ]· fst OddTenth.stable (fst to-seven z)) (sym e)
          ∙ sym (homPresℤ· from-nine (fst from-four v) (pos 4))
          ∙ cong (fst from-nine) (StableLower.Estimates.fourth v)
          ∙ pres1 (snd from-nine) }) im)
    where
    y : fst (A 7)
    y = fst to-seven (eight t)
    three : pos 3 ℤ[ A 7 ]· y ≡ G.1g
    three = cong (pos 3 ℤ[ A 7 ]·_) (homPresℤ· to-seven t (pos 8))
      ∙ sym (multiply (A 7) (fst to-seven t) 3 8) ∙ Odd.period (fst to-seven t)

module FromBottom (t : fst (A 5)) (im : isInIm E₄ (eight t))
    (nz : ¬ (eight t ≡ U.1g)) (small : Small) where
  private
    project : GroupHom K (A 6)
    project = fst , makeIsGroupHom (λ _ _ → refl)
    a : fst K
    a = fst E₅ (eight t) , bottom t im
    module C = Generated K a 2 (kerGroup≡ E₆ (SixthExponent.annihilate (fst a) (snd a)))
    first : ¬ (C.map (1 , tt) ≡ V.1g)
    first p = nz (FifthInjection.injective _ (sym (H.·IdR _) ∙ cong fst p))
    module Check = CyclicTests.Test.For 2 (1 , tt) (1 , tt) tt C.hom first first

  kernel-chart : GroupEquiv (ℤGroup/ 3) K
  kernel-chart = Check.chart small

  abstract
    -- Every class killed by E₆E₅ is a multiple of 8t, hence a suspension.
    descends : (y : fst (A 5)) → isInKer to-seven y → isInIm E₄ y
    descends y p = T.map (λ { (u , e) → k ℤ[ A 4 ]· u ,
      homPresℤ· E₄ u k ∙ cong (k ℤ[ A 5 ]·_) e ∙ same }) im
      where
      b : fst K
      b = fst E₅ y , p
      k : Cubical.Data.Int.Base.ℤ
      k = pos (fst (invEq (fst kernel-chart) b))
      same : k ℤ[ A 5 ]· eight t ≡ y
      same = isInjective→isMono E₅ FifthInjection.injective
        {x = k ℤ[ A 5 ]· eight t} {y = y}
        (homPresℤ· E₅ (eight t) k ∙ sym (homPresℤ· project a k) ∙ cong fst (secEq (fst kernel-chart) b))

    detect : (x : fst Fibre) → fst q x ≡ w → Detected (fst read x)
    detect x p h = separated x p (descends _ (homPresℤ· to-seven (fst read x) (pos 8) ∙ h))

    stable : T.∥ GroupEquiv (ℤGroup/ 6) (A 12) ∥₁
    stable = T.map (λ { (x , p) → Odd.FromEight.chart (fst to-seven (fst read x)) (detect x p) }) lifts

module FromPeriod (t : fst (A 5)) (nz : ¬ (pos 24 ℤ[ A 5 ]· t ≡ U.1g)) =
  Odd.FromEight (fst to-seven t) (from-twenty-four t nz)
