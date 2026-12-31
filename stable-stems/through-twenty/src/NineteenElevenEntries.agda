{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenElevenEntries where

-- Both stable binary axes come from S¹¹. The fifteenth-stem
-- projection is monic there and contains every double. This is
-- enough for the left entry 4ρ₂ in the symbol for ξ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import SuspensionComposition using (iterate; raise; module Post)
open import HopfWitnesses using (η₆₀; ν₆₁; σ; σ₄₆; σ₅₃)
import RhoNuBracket
open RhoNuBracket.Entry using (τ; eight; β)
module Long = RhoNuBracket.Choice
import BarSigmaChoice as Short
import BarSigmaAxis as ShortAxis
import FifteenThroughThirteen as Fifteen
import FifteenUpperKernel
import FifteenTwelfthPassage as Passage
open import DyadicPowers using (dyadic; natural)
import MuSeventeen
open MuSeventeen.Last using (X; ρ₂)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Data.Int.Base using (pos)
open import CyclicDyadic using (module Powers)
import IndexedSuspensions as I
import TodaImageLift
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import HigherStems.ScalarComposition using (source-degree)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import StableStems.Third using (third-stem)
open ST using (∣_∣₂)
open IsGroupHom

private
  abstract
    preimage : {A B : Group₀} (f : GroupHom A B) → isInjective f → (y : fst B) →
      isInIm f y → Σ[ x ∈ fst A ] fst f x ≡ y
    preimage {B = B} f mono y = T.rec (λ u v →
      Σ≡Prop (λ _ → GroupStr.is-set (snd B) _ _)
        (isInjective→isMono f mono {fst u} {fst v} (snd u ∙ sym (snd v)))) (λ v → v)

  module Along {A B D : Group₀} (p : GroupEquiv A B) (q : GroupEquiv A D) (f : GroupHom B D)
      (triangle : (x : fst A) → fst f (fst (fst p) x) ≡ fst (fst q) x) where
    abstract
      onto : isSurjective f
      onto x = T.∣ fst (fst p) (invEq (fst q) x) , triangle _ ∙ secEq (fst q) x ∣₁

      mono : isInjective f
      mono x t = sym (secEq (fst p) x) ∙ cong (fst (fst p)) (sym (retEq (fst q) (invEq (fst p) x))
        ∙ cong (invEq (fst q)) (sym (triangle (invEq (fst p) x)) ∙ cong (fst f) (secEq (fst p) x)
          ∙ t ∙ sym (pres1 (snd q))) ∙ retEq (fst q) _) ∙ pres1 (snd p)

  module M = Along idGroupEquiv (compGroupEquiv Fifteen.stable (Stem.stabilize 15 29)) (iterate 27 12 33)
    (λ x → sym (I.Classes.unpack 60 45 _ _ (I.through 15 0 29 (fst (fst Fifteen.stable) x))))
    using (mono; onto)
  module N = Along (Stem.stabilize 3 21) (Stem.stabilize 3 56) (iterate 28 25 35)
    (λ x → sym (I.Classes.unpack 63 60 _ _ (I.through 3 21 35 x))) using (mono; onto)
  module O = Along (Stem.stabilize 0 24) (Stem.stabilize 0 59) (iterate 25 25 35)
    (λ x → sym (I.Classes.unpack 60 60 _ _ (I.through 0 24 35 x))) using (mono; onto)
  module P = Along (Stem.stabilize 1 22) (Stem.stabilize 1 57) (iterate 25 24 35)
    (λ x → sym (I.Classes.unpack 60 59 _ _ (I.through 1 22 35 x))) using (mono; onto)

  abstract
    lower-mono : isInjective (iterate 25 10 35)
    lower-mono x p = sym (retEq (fst Passage.step) x) ∙ cong (invEq (fst Passage.step))
      (Passage.injective (fst Passage.E₁₁ x) (M.mono (fst Passage.E₁₂ (fst Passage.E₁₁ x)) p)
        ∙ sym (pres1 (snd Passage.step))) ∙ retEq (fst Passage.step) _

    twice : (x : fst X) → isInIm (iterate 25 10 35) (dyadic X 1 x)
    twice x = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , q) → invEq (fst Passage.step) u ,
        cong (fst (iterate 27 12 33)) (cong (fst Passage.E₁₂) (secEq (fst Passage.step) u) ∙ q)
        ∙ natural (iterate 27 12 33) 1 v ∙ cong (dyadic X 1) t })
      (Passage.J.exact (dyadic FifteenUpperKernel.B₁₃ 1 v)
        (cong (fst Passage.H) (sym (Powers.read FifteenUpperKernel.B₁₃ 1 v))
          ∙ homPresℤ· Passage.H v (pos 2) ∙ Passage.period v)) }) (M.onto x)

  σ₁₁ = raise 14 7 3 σ
  σ₁₈ = raise 14 7 10 σ
  Y = Stem.G 3 56
  abstract
    high-period : Period 8 Y ∣ β ∣₂
    high-period = cong (pos 8 ℤ[ Y ]·_) (source-degree 63 3 ν₆₁)
      ∙ sym (multiply Y ∣ ν₆₁ ∣₂ 8 3) ∙ Chart.period 23 Y (third-stem 56) ∣ ν₆₁ ∣₂

square = ∣ σ₁₁ ∘∙ σ₁₈ ∣₂
abstract
  mono : isInjective (iterate 25 10 35)
  mono = lower-mono

  third : isInjective (iterate 28 25 35)
  third = N.mono

  trivial : isInjective (iterate 28 24 35)
  trivial x _ = isContr→isProp (fourth-stem 19) x _

  square-up : fst (iterate 24 10 35) square ≡ ∣ ShortAxis.sq ∣₂
  square-up = Post.natural 24 17 10 σ₁₁ 35 ∣ σ₁₈ ∣₂
    ∙ cong (fst (π'∘∙Hom 59 (raise 17 10 35 σ₁₁))) (TodaImageLift.Classes.on-map 24 17 35 σ₁₈)
    ∙ cong ∣_∣₂ (sym (cong₂ _∘∙_
      (I.Maps.unpack 52 45 σ₄₆ _ (I.combine 14 7 3 35 σ))
      (I.Maps.unpack 59 52 σ₅₃ _ (I.combine 14 7 10 35 σ))))

  rho-down : Σ[ x ∈ fst (π'Gr 25 (SuspensionComposition.S 10)) ] fst (iterate 25 10 35) x ≡ τ
  rho-down = preimage (iterate 25 10 35) lower-mono _ (twice (dyadic X 1 ρ₂))

  eight-down : Σ[ x ∈ fst (Stem.G 0 24) ] fst (iterate 25 25 35) x ≡ ∣ eight ∣₂
  eight-down = preimage (iterate 25 25 35) O.mono _ (O.onto _)

  eta-down : Σ[ x ∈ fst (Stem.G 1 22) ] fst (iterate 25 24 35) x ≡ ∣ η₆₀ ∣₂
  eta-down = preimage (iterate 25 24 35) P.mono _ (P.onto _)

  beta-down : Σ[ x ∈ fst (Stem.G 3 21) ] fst (iterate 28 25 35) x ≡ ∣ β ∣₂
  beta-down = preimage (iterate 28 25 35) N.mono _ (N.onto _)

  nu-down : Σ[ x ∈ fst (Stem.G 3 21) ] fst (iterate 28 25 35) x ≡ ∣ ν₆₁ ∣₂
  nu-down = preimage (iterate 28 25 35) N.mono _ (N.onto _)

  beta-period : Period 8 (Stem.G 3 21) (fst beta-down)
  beta-period = N.mono _ (homPresℤ· (iterate 28 25 35) (fst beta-down) (pos 8)
    ∙ cong (pos 8 ℤ[ Y ]·_) (snd beta-down) ∙ high-period)
