{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesFourthSix where

private
  module WordCancellation where
    -- Cancelling two before changing coefficients is important. The
    -- ordinary square of a divided power is already zero modulo two.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (isoFunInjective; isoToPath)
    open import Cubical.Foundations.Equiv using (equivToIso; invEquiv)
    open import Cubical.Data.Int using (pos; ·lCancel; abs)
    open import Cubical.Data.Nat using (ℕ; snotz; module PlusBis)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    import Cubical.HITs.James.Base as J
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as H
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnected; isConnectedSubtr)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.Groups.Connected using (H⁰-connected)
    open import StemSeven.JamesPowers using (mul)
    open import SevenRestriction using (U; encode)
    import WordDifferentiation
    open PlusBis

    private
      W = J.James (S₊∙ 6)
      module D = WordDifferentiation.Letters 4
      connected₆ = subst (isConnected 2) (isoToPath (equivToIso encode))
        (isConnectedSubtr 2 5 (isConnectedPath 7 (sphereConnected 7) _ _))
      paths : (w : W) → T.∥ J.[] ≡ w ∥₁
      paths w = H.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 connected₆ J.[] w))
      zero = H⁰-connected J.[] paths
      read = GroupIso→GroupHom zero
      pull = coHomIso 24 (equivToIso (invEquiv encode))
      Cancel : (n : ℕ) → Type₀
      Cancel n = (x y : coHom n W) → mul 2 x ≡ mul 2 y → x ≡ y

      abstract
        base : Cancel 0
        base x y p = isoFunInjective (fst zero) x y
          (·lCancel (pos 2) (fst read x) (fst read y)
            (ℤ·≡· (pos 2) (fst read x) ∙ sym (homPresℤ· read x (pos 2))
            ∙ cong (fst read) p ∙ homPresℤ· read y (pos 2)
            ∙ sym (ℤ·≡· (pos 2) (fst read y))) (λ q → snotz (cong abs q)))

        step : (n : ℕ) → Cancel n → Cancel (6 +' n)
        step n c x y p = D.On.mono n {x} {y} (c (fst f x) (fst f y)
          (sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ homPresℤ· f y (pos 2)))
          where
          f : GroupHom (coHomGr (6 +' n) W) (coHomGr n W)
          f = D.On.derivative n

    abstract
      cancel : (x y : coHom 24 U) → mul 2 x ≡ mul 2 y → x ≡ y
      cancel x y p = isoFunInjective (fst pull) x y
        (step 18 (step 12 (step 6 (step 0 base))) (fst f x) (fst f y)
          (sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ homPresℤ· f y (pos 2)))
        where
        f : GroupHom (coHomGr 24 U) (coHomGr 24 W)
        f = GroupIso→GroupHom pull

-- Pulling the second class on ΩS¹³ back to ΩS⁷ gives three
-- times the fourth class, by multiplying divided powers integrally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣)
open import StemSeven.JamesPowers using (mul; right; left)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import SevenRestriction using (U; encode; u; letter; module Target)
import JamesWordClasses
import EvenWordPowers
import StemSeven.JamesInduction as Ind
open WordCancellation using (cancel)

module W = EvenWordPowers.For 4
module Q = EvenWordPowers.For 10
module J = JamesWordClasses.At 4

abstract
  commute₆ : {A : Type₀} (x y : coHom 6 A) → x ⌣ y ≡ y ⌣ x
  commute₆ {A} x y = gradedComm-⌣ 6 6 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 6 6) refl)
    ∙ transportRefl _
  commute₁₂ : {A : Type₀} (x y : coHom 12 A) → x ⌣ y ≡ y ⌣ x
  commute₁₂ {A} x y = gradedComm-⌣ 12 12 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 12 12) refl)
    ∙ transportRefl _

fourth = W.power 3 ∘ fst encode
second = Q.quadratic ∘ fst Target.encode

private
  module A = W.Even commute₆
  module B = Q.Even commute₁₂
  G = coHomGr 24 U
  x : coHom 6 U
  x = S.∣ W.linear ∘ fst encode ∣₂
  y : coHom 12 U
  y = S.∣ W.quadratic ∘ fst encode ∣₂
  z : coHom 18 U
  z = S.∣ W.power 2 ∘ fst encode ∣₂
  v : coHom 24 U
  v = S.∣ fourth ∣₂

  e = elim.isIsoPrecompose (toSusp (S₊∙ 12)) 14
    (λ _ → coHomK 12 , Tr.isOfHLevelTrunc 14)
    (isConnectedFunSubtr 14 10 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))

  abstract
    linear-agrees : S.∣ W.linear ∣₂ ≡ S.∣ J.linear ∣₂
    linear-agrees = Ind.On.induction (S₊∙ 6) 6 W.linear J.linear refl λ a w ih →
      cong (S.∣ W.u ∘ a ∣₂ +ₕ_) ih

    aligned : y ≡ S.∣ J.quadratic ∘ fst encode ∣₂
    aligned = cong (coHomFun 12 (fst encode))
      (Ind.On.induction (S₊∙ 6) 12 W.quadratic J.quadratic refl λ a w ih →
        cong₂ _+ₕ_ (cong (S.∣ W.u ∘ a ∣₂ ⌣_) (cong (coHomFun 6 w) linear-agrees)) ih)

    reassociate : x ⌣ (x ⌣ y) ≡ (x ⌣ x) ⌣ y
    reassociate = assoc-⌣ 6 6 12 x x y
      ∙ cong (λ p → subst (λ k → coHom k U) p ((x ⌣ x) ⌣ y))
        (isSetℕ _ _ (sym (PlusBis.+'-assoc 6 6 12)) refl) ∙ transportRefl _

    product : y ⌣ y ≡ mul 2 (mul 3 v)
    product = cancel (y ⌣ y) (mul 2 (mul 3 v))
      (sym (left 12 12 2 y y) ∙ cong (_⌣ y) (sym (A.divided 0 (fst encode)))
        ∙ sym reassociate ∙ cong (x ⌣_) (A.divided 1 (fst encode))
        ∙ right 6 18 3 x z ∙ cong (mul 3) (A.divided 2 (fst encode))
        ∙ sym (multiply G v 3 4) ∙ multiply G v 4 3 ∙ multiply G (mul 3 v) 2 2)

    letter-agrees : Q.linear ∘ fst Target.encode ≡ u
    letter-agrees = isoFunInjective e (Q.linear ∘ fst Target.encode) u
      (funExt λ t → cong Q.linear (Target.one t) ∙ rUnitₖ 12 _ ∙ sym (letter t))

module On (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ J.quadratic ∘ fst encode ∣₂) where
  private
    a : coHom 12 U
    a = S.∣ Q.linear ∘ fst Target.encode ∘ fst h ∣₂
    b : coHom 24 U
    b = S.∣ second ∘ fst h ∣₂

  abstract
    formula : S.∣ second ∘ fst h ∣₂ ≡ mul 3 S.∣ fourth ∣₂
    formula = cancel b (mul 3 v)
      (sym (B.divided 0 (fst Target.encode ∘ fst h))
        ∙ cong (λ z → z ⌣ z) agree ∙ product)
      where
      agree : a ≡ y
      agree = cong (λ l → S.∣ l ∘ fst h ∣₂) letter-agrees ∙ p ∙ sym aligned
