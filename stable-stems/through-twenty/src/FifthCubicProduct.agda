{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthCubicProduct where

private
  module WordCancellation where
    -- Cancelling two before changing coefficients is important. The
    -- ordinary square of a divided power is already zero modulo two.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (isoFunInjective)
    open import Cubical.Foundations.Equiv using (equivToIso; invEquiv)
    open import Cubical.Data.Int using (pos; ·lCancel; abs)
    open import Cubical.Data.Nat using (ℕ; snotz; module PlusBis)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.James.Base as J
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as H
    open import Cubical.Homotopy.Connected using (isConnectedPath)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.Groups.Connected using (H⁰-connected)
    open import StemSeven.JamesPowers using (mul)
    open import FiveVanish using (connected₄)
    open import FiveClasses using (encode)
    open import FiveRestriction using (U)
    import WordDifferentiation
    open PlusBis

    private
      W = J.James (S₊∙ 4)
      module D = WordDifferentiation.Letters 2
      paths : (w : W) → T.∥ J.[] ≡ w ∥₁
      paths w = H.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 connected₄ J.[] w))
      zero = H⁰-connected J.[] paths
      read = GroupIso→GroupHom zero
      pull = coHomIso 20 (equivToIso (invEquiv encode))
      Cancel : (n : ℕ) → Type₀
      Cancel n = (x y : coHom n W) → mul 2 x ≡ mul 2 y → x ≡ y

      abstract
        base : Cancel 0
        base x y p = isoFunInjective (fst zero) x y
          (·lCancel (pos 2) (fst read x) (fst read y)
            (ℤ·≡· (pos 2) (fst read x) ∙ sym (homPresℤ· read x (pos 2))
            ∙ cong (fst read) p ∙ homPresℤ· read y (pos 2)
            ∙ sym (ℤ·≡· (pos 2) (fst read y))) (λ q → snotz (cong abs q)))

        step : (n : ℕ) → Cancel n → Cancel (4 +' n)
        step n c x y p = D.On.mono n {x} {y} (c (fst f x) (fst f y)
          (sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ homPresℤ· f y (pos 2)))
          where
          f : GroupHom (coHomGr (4 +' n) W) (coHomGr n W)
          f = D.On.derivative n

    abstract
      cancel : (x y : coHom 20 U) → mul 2 x ≡ mul 2 y → x ≡ y
      cancel x y p = isoFunInjective (fst pull) x y
        (step 16 (step 12 (step 8 (step 4 (step 0 base)))) (fst f x) (fst f y)
          (sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ homPresℤ· f y (pos 2)))
        where
        f : GroupHom (coHomGr 20 U) (coHomGr 20 W)
        f = GroupIso→GroupHom pull

-- The final mixed coefficient is ten, a unit modulo three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
import Cubical.HITs.SetTruncation as S
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣)
open import StemSeven.JamesPowers using (mul; right; left)
open import StemThree.TwoPrimaryReadout using (multiply)
open import EvenWordSquare using (module Four; commute₄)
import FourthWordPower as W
import FifthWordPower as Z
open WordCancellation using (cancel)
open import FiveClasses using (encode)
open import FiveRestriction using (U)

private
  module A = Four.Even commute₄
  G = coHomGr 20 U
  x : coHom 4 U
  x = S.∣ Four.linear ∘ fst encode ∣₂
  v : coHom 16 U
  v = S.∣ W.quartic ∘ fst encode ∣₂
  q : coHom 20 U
  q = S.∣ Z.quintic ∘ fst encode ∣₂

y : coHom 8 U
y = S.∣ Four.quadratic ∘ fst encode ∣₂
z : coHom 12 U
z = S.∣ W.cubic ∘ fst encode ∣₂

private
  abstract
    reassociate : x ⌣ (x ⌣ z) ≡ (x ⌣ x) ⌣ z
    reassociate = assoc-⌣ 4 4 12 x x z
      ∙ cong (λ p → subst (λ k → coHom k U) p ((x ⌣ x) ⌣ z))
        (isSetℕ _ _ (sym (PlusBis.+'-assoc 4 4 12)) refl) ∙ transportRefl _

abstract
  product : y ⌣ z ≡ mul 10 S.∣ Z.quintic ∘ fst encode ∣₂
  product = cancel (y ⌣ z) (mul 10 q)
    (sym (left 8 12 2 y z) ∙ cong (_⌣ z) (sym (A.square (fst encode)))
      ∙ sym reassociate ∙ cong (x ⌣_) (W.fourth (fst encode))
      ∙ right 4 16 4 x v ∙ cong (mul 4) (Z.fifth (fst encode))
      ∙ sym (multiply G q 4 5) ∙ multiply G q 2 10)
