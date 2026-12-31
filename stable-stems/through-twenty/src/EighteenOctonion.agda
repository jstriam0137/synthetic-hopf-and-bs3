{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenOctonion where

-- An order-eight class on S⁷. The 2-primary eleventh-stem line
-- embeds under the Whitehead square of S⁸. Its first octonionic
-- coordinate is twice the input up to sign, so the fourth multiple
-- must remain visible in the second coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; _→∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import BinarySaturation using (Part)
open import DyadicScale using (doubles)
open import EighteenEightBound using (A₇; A₈; U; module U₈)
open import EighteenEightKernel using (line; mono; P)
import OctonionicSquare as O
open S using (∣_∣₂)

module D = Chart 7 U₈.C Cubical.Algebra.Group.MorphismProperties.idGroupEquiv
ζ₁₅ = fst U₈.line fone
ζ₁₄ = invEq (fst (Stem.step 11 1)) ζ₁₅

δ· : fst (Stem.G 11 1) → fst A₇
δ· = S.rec S.squash₂ (λ g → S.map (_∘∙ g) O.δ)

generator = δ· ζ₁₄

private
  Exact : fst A₇ → Type₀
  Exact x = Period 8 A₇ x × (¬ Period 4 A₇ x)

  abstract
    detected : ¬ Period 4 A₈ (fst line fone)
    detected z = snotz (D.detect 4 (mono _ (homPresℤ· line fone (pos 4) ∙ z)))

    read : (x : fst (Stem.G 11 1)) → fst (fst (Stem.step 11 1)) x ≡ ζ₁₅ → Exact (δ· x)
    read = S.elim (λ _ → isProp→isSet (isPropΠ λ _ →
      isProp× (S.squash₂ _ _) (isPropΠ λ _ → Empty.isProp⊥))) λ g t →
      let module B = O.On 24 g
          power = subst (Period 8 U) (sym t) (U₈.member fone)
      in snd (B.necessary 8 (send {n = 8} P B.top power)) ,
        λ q → detected (subst (Period 4 A₈) (cong (fst P) t) (B.sufficient 4 power q))

    exact : Exact generator
    exact = read ζ₁₄ (secEq (fst (Stem.step 11 1)) ζ₁₅)

abstract
  eight : Period 8 A₇ generator
  eight = fst exact

  large : ¬ Period 4 A₇ generator
  large = snd exact

  large-seven : T.∥ Σ[ x ∈ Part A₇ ] ¬ Period 4 A₇ (fst x) ∥₁
  large-seven = T.∣ (generator , T.∣ 3 , doubles A₇ 3 generator ∙ eight ∣₁) , large ∣₁
