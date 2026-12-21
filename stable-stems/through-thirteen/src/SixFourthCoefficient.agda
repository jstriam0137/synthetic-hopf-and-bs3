{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixFourthCoefficient where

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
    open import SixColumnsTest renaming (connected to connected₅)
    open import SixRestriction using (encode; U)
    import WordDifferentiation
    open PlusBis

    private
      W = J.James (S₊∙ 5)
      module D = WordDifferentiation.Letters 3
      paths : (w : W) → T.∥ J.[] ≡ w ∥₁
      paths w = H.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 connected₅ J.[] w))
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

        step : (n : ℕ) → Cancel n → Cancel (5 +' n)
        step n c x y p = D.On.mono n {x} {y} (c (fst f x) (fst f y)
          (sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ homPresℤ· f y (pos 2)))
          where
          f : GroupHom (coHomGr (5 +' n) W) (coHomGr n W)
          f = D.On.derivative n

    abstract
      cancel : (x y : coHom 20 U) → mul 2 x ≡ mul 2 y → x ≡ y
      cancel x y p = isoFunInjective (fst pull) x y
        (step 15 (step 10 (step 5 (step 0 base))) (fst f x) (fst f y)
          (sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ homPresℤ· f y (pos 2)))
        where
        f : GroupHom (coHomGr 20 U) (coHomGr 20 W)
        f = GroupIso→GroupHom pull

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import OddWordFourth using (module Ten; commute; quartic)
open import SixRestriction using (U; V; encode; u; letter; module Target)
open import SixColumnsWords using (quadratic)
import OddWordFourth as W

second = Ten.quadratic ∘ fst Target.encode
fourth = quartic ∘ fst encode

private
  module B = Ten.Even commute
  pull = elim.isIsoPrecompose (toSusp (S₊∙ 10)) 12
    (λ _ → coHomK 10 , T.isOfHLevelTrunc 12)
    (isConnectedFunSubtr 12 8 _ (isConnectedσ 9 {A = S₊∙ 10} (sphereConnected 10)))
  abstract
    linear : Ten.linear ∘ fst Target.encode ≡ u
    linear = isoFunInjective pull (Ten.linear ∘ fst Target.encode) u (funExt λ x →
      cong Ten.linear (Target.one x) ∙ rUnitₖ 10 T.∣ x ∣ₕ ∙ sym (letter x))

module On (h : Ω (S₊∙ 6) →∙ Ω (S₊∙ 11))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂) where
  abstract
    formula : S.∣ second ∘ fst h ∣₂ ≡ S.∣ fourth ∣₂
    formula = WordCancellation.cancel S.∣ second ∘ fst h ∣₂ S.∣ fourth ∣₂
      (sym (B.square (fst Target.encode ∘ fst h))
        ∙ cong (λ (z : coHom 10 U) → z ⌣ z) (cong (λ (f : V → coHomK 10) → S.∣ f ∘ fst h ∣₂) linear ∙ p)
        ∙ W.fourth (fst encode))
