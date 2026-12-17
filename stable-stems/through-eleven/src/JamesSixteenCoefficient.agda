{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesSixteenCoefficient where

private
  module WordCancellation where
    -- Cancelling two before changing coefficients is important. The
    -- ordinary square of a divided power is already zero modulo two.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (isoFunInjective)
    open import Cubical.Foundations.Equiv using (equivToIso; invEquiv)
    open import Cubical.Data.Int using (pos; ·lCancel; abs)
    open import Cubical.Data.Nat using (ℕ; snotz; module PlusBis)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; isMono)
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
      pull = coHomIso 16 (equivToIso (invEquiv encode))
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
      cancel : (x y : coHom 16 U) → mul 2 x ≡ mul 2 y → x ≡ y
      cancel x y p = isoFunInjective (fst pull) x y
        (step 12 (step 8 (step 4 (step 0 base))) (fst f x) (fst f y)
          (sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ homPresℤ· f y (pos 2)))
        where
        f : GroupHom (coHomGr 16 U) (coHomGr 16 W)
        f = GroupIso→GroupHom pull

-- For h : ΩS⁵ → ΩS⁹ induced by pairs of letters, h*D₂ = 3D₄.
-- A simultaneous change of sign of the degree-eight coordinate drops
-- out when we square it. Only then do we cancel two over the integers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣; -ₕDistₗ; -ₕDistᵣ)
open import StemSeven.JamesPowers using (mul; right; left)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.JamesReading as J
import StemSeven.JamesQuadratic as Q
import StemSeven.LoopPower as L
import StemSeven.JamesProduct as P
import StemSeven.JamesInduction as Ind
open import EvenWordSquare using (module Four; module Eight; commute₄; commute₈)
import FourthWordPower as W
open WordCancellation using (cancel)
open import FiveClasses using (encode; quadratic)
open import FiveRestriction using (U; V)
import FiveVanishNine as N
import Cubical.Algebra.Group.Properties as GP

fourth = W.quartic ∘ fst encode
second = Eight.quadratic ∘ fst N.Target.encode
letter = Eight.linear ∘ fst N.Target.encode

private
  module A = Four.Even commute₄
  module B = Eight.Even commute₈
  G = coHomGr 16 U
  x : coHom 4 U
  x = S.∣ Four.linear ∘ fst encode ∣₂
  y : coHom 8 U
  y = S.∣ Four.quadratic ∘ fst encode ∣₂
  z : coHom 12 U
  z = S.∣ W.cubic ∘ fst encode ∣₂
  v : coHom 16 U
  v = S.∣ fourth ∣₂

  abstract
    linear-agrees : S.∣ Four.linear ∣₂ ≡ S.∣ P.linear ∣₂
    linear-agrees = Ind.On.induction (S₊∙ 4) 4 Four.linear P.linear refl λ a w ih →
      cong (S.∣ Four.u ∘ a ∣₂ +ₕ_) ih

    aligned : y ≡ S.∣ L.quadratic ∣₂
    aligned = cong (coHomFun 8 (fst encode))
      (Ind.On.induction (S₊∙ 4) 8 Four.quadratic P.quadratic refl λ a w ih →
        cong₂ _+ₕ_ (cong (S.∣ Four.u ∘ a ∣₂ ⌣_) (cong (coHomFun 4 w) linear-agrees)) ih)
      ∙ cong S.∣_∣₂ (sym quadratic)

    reassociate : x ⌣ (x ⌣ y) ≡ (x ⌣ x) ⌣ y
    reassociate = assoc-⌣ 4 4 8 x x y
      ∙ cong (λ p → subst (λ k → coHom k U) p ((x ⌣ x) ⌣ y))
        (isSetℕ _ _ (sym (PlusBis.+'-assoc 4 4 8)) refl) ∙ transportRefl _

    product : y ⌣ y ≡ mul 2 (mul 3 v)
    product = cancel (y ⌣ y) (mul 2 (mul 3 v))
      (sym (left 8 8 2 y y) ∙ cong (_⌣ y) (sym (A.square (fst encode)))
        ∙ sym reassociate ∙ cong (x ⌣_) (W.third (fst encode))
        ∙ right 4 12 3 x z ∙ cong (mul 3) (W.fourth (fst encode))
        ∙ sym (multiply G v 3 4) ∙ multiply G v 4 3 ∙ multiply G (mul 3 v) 2 2)

  pull = S.setTruncIso (elim.isIsoPrecompose (fst J.read-word) 10
    (λ _ → coHomK 8 , Tr.isOfHLevelTrunc 10)
    (isConnectedFunSubtr 10 2 _ J.M.read-connected))

module On (h : Ω (S₊∙ 5) →∙ Ω (S₊∙ 9))
  (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse) where
  private
    a : coHom 8 U
    a = S.∣ letter ∘ fst h ∣₂
    b : coHom 16 U
    b = S.∣ second ∘ fst h ∣₂

    abstract
      back : Iso.fun pull y ≡ S.∣ Q.quadratic₂ ∣₂
      back = cong (Iso.fun pull) aligned ∙ cong S.∣_∣₂ (funExt L.quadratic-stage)

      stage : Iso.fun pull a ≡ S.∣ (λ w → Tr.∣ fst J.collapse w ∣ₕ) ∣₂
      stage = cong S.∣_∣₂ (funExt λ w → cong letter (cong (λ f → fst f w) p)
        ∙ cong Eight.linear (N.Target.one (fst J.collapse w))
        ∙ rUnitₖ 8 _)

      sign : (y ≡ a) ⊎ (y ≡ -ₕ a)
      sign = choose Q.collapse-calibration
        where
        d : coHom 8 (typ J.stage)
        d = S.∣ (λ w → Tr.∣ fst J.collapse w ∣ₕ) ∣₂
        choose : (S.∣ Q.quadratic₂ ∣₂ ≡ d) ⊎ (S.∣ Q.quadratic₂ ∣₂ ≡ -ₕ d) →
          (y ≡ a) ⊎ (y ≡ -ₕ a)
        choose (inl r) = inl (isoFunInjective pull y a (back ∙ r ∙ sym stage))
        choose (inr r) = inr (isoFunInjective pull y (-ₕ a) (back ∙ r ∙ cong -ₕ_ (sym stage)))

      same : (y ≡ a) ⊎ (y ≡ -ₕ a) → y ⌣ y ≡ a ⌣ a
      same (inl r) = cong (λ t → t ⌣ t) r
      same (inr r) = cong (λ t → t ⌣ t) r ∙ sym (-ₕDistₗ 8 8 a (-ₕ a))
        ∙ cong -ₕ_ (sym (-ₕDistᵣ 8 8 a a)) ∙ GP.GroupTheory.invInv G (a ⌣ a)

  abstract
    formula : S.∣ second ∘ fst h ∣₂ ≡ mul 3 S.∣ fourth ∣₂
    formula = cancel b (mul 3 v)
      (sym (B.square (fst N.Target.encode ∘ fst h)) ∙ sym (same sign) ∙ product)
