{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaImage where

-- For the existence of the fourfold bracket it suffices to hit
-- one specific class by ν. Surjectivity on all of stem 13 would
-- give this before knowing whether α₁β₁ is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (commute)
open import StableStems.Range using (module Stem)
open import TenthSuspensions using (A)
open import ThirteenJames using (Stable)
open import ThirteenImage using (ν-action; image)
open import ThirteenAlphaBeta using (αβ; three)
open import EpsilonObstruction using (obstruction; twice; Defined; criterion)
import KappaFamily as K

private
  module X = GroupStr (snd Stable)
  module Y = GroupStr (snd K.G)
  up = Stem.stabilize 13 3
  down = GroupEquiv→GroupHom (invGroupEquiv up)
  open IsGroupHom

δ : fst Stable
δ = fst down obstruction

abstract
  two : Period 2 Stable δ
  two = send {n = 2} down obstruction twice

  exponent : (x : fst (A 12)) → Period 3 Stable (fst ν-action x)
  exponent x = T.rec (X.is-set _ _) (λ { (j , t) →
    cong (pos 3 ℤ[ Stable ]·_) (sym t) ∙ commute Stable 3 (fst j) αβ
      ∙ cong (pos (fst j) ℤ[ Stable ]·_) three ∙ rUnitℤ· Stable (pos (fst j)) }) (image x)

  hit : isInIm ν-action δ → δ ≡ X.1g
  hit p = sym (X.·IdR δ) ∙ cong (δ X.·_) (sym two)
    ∙ T.rec (X.is-set _ _) (λ { (x , q) → cong (pos 3 ℤ[ Stable ]·_) (sym q) ∙ exponent x }) p

  exact : Defined ≡ isInIm ν-action δ
  exact = sym criterion ∙ hPropExt (Y.is-set _ _) T.squash₁
    (λ p → T.∣ GroupStr.1g (snd (A 12)) ,
      pres1 (snd ν-action) ∙ sym (cong (fst down) p ∙ pres1 (snd down)) ∣₁)
    (λ p → sym (secEq (fst up) obstruction) ∙ cong (fst (fst up)) (hit p) ∙ pres1 (snd up))

  sufficient : isSurjective ν-action → Defined
  sufficient onto = transport (sym exact) (onto δ)
