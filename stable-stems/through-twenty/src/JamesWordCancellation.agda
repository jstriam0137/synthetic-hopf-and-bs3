{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesWordCancellation where

-- In every word degree, multiplication by a positive integer is
-- injective. Iterated leading-letter differentiation reduces the
-- claim to cancellation in H⁰ of the connected James space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Equiv using (_≃_; equivToIso; invEquiv)
open import Cubical.Data.Int using (pos; ·lCancel; abs)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; module PlusBis)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.James.Base as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as H
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Connected using (H⁰-connected)
open import StemSeven.JamesPowers using (mul)
import WordDifferentiation
open PlusBis

module On (l : ℕ) where
  d = suc (suc l)
  W = J.James (S₊∙ d)
  degree : ℕ → ℕ
  degree zero = 0
  degree (suc n) = d +' degree n

  module At (m : ℕ) (connected : isConnected 2 W) where
    module D = WordDifferentiation.Letters l
    paths : (w : W) → T.∥ J.[] ≡ w ∥₁
    paths w = H.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 connected J.[] w))
    initial = H⁰-connected J.[] paths
    read = GroupIso→GroupHom initial
    Cancel : (n : ℕ) → Type₀
    Cancel n = (x y : coHom n W) → mul (suc m) x ≡ mul (suc m) y → x ≡ y

    abstract
      base : Cancel 0
      base x y p = isoFunInjective (fst initial) x y
        (·lCancel (pos (suc m)) (fst read x) (fst read y)
          (ℤ·≡· (pos (suc m)) (fst read x) ∙ sym (homPresℤ· read x (pos (suc m)))
          ∙ cong (fst read) p ∙ homPresℤ· read y (pos (suc m))
          ∙ sym (ℤ·≡· (pos (suc m)) (fst read y))) (λ q → snotz (cong abs q)))

      step : (n : ℕ) → Cancel n → Cancel (d +' n)
      step n c x y p = D.On.mono n {x} {y} (c (fst f x) (fst f y)
        (sym (homPresℤ· f x (pos (suc m))) ∙ cong (fst f) p ∙ homPresℤ· f y (pos (suc m))))
        where
        f : GroupHom (coHomGr (d +' n) W) (coHomGr n W)
        f = D.On.derivative n

    each : (n : ℕ) → Cancel (degree n)
    each zero = base
    each (suc n) = step (degree n) (each n)

    module Along {U : Type₀} (encode : U ≃ W) (n : ℕ) where
      private
        pull = coHomIso (degree n) (equivToIso (invEquiv encode))
        f : GroupHom (coHomGr (degree n) U) (coHomGr (degree n) W)
        f = GroupIso→GroupHom pull

      abstract
        cancel : (x y : coHom (degree n) U) → mul (suc m) x ≡ mul (suc m) y → x ≡ y
        cancel x y p = isoFunInjective (fst pull) x y
          (each n (fst f x) (fst f y)
            (sym (homPresℤ· f x (pos (suc m))) ∙ cong (fst f) p ∙ homPresℤ· f y (pos (suc m))))
