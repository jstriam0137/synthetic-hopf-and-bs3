{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveLeadingWordRecovery where

-- The heights on the largest term determine every square in the word.
-- Reading the top layer recovers its degree. Removing the top layer
-- recovers the preceding heights, including every unused variable.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; predℕ; _+_)
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Cubical.Data.Bool using (false; true)
import Cubical.Data.List.Base as L
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
import HopfInvariantOne.Algebra.AdmissibleWords as W
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep
open import HopfInvariantOne.Algebra.ProjectiveLeadingPrefix
open import HopfInvariantOne.Algebra.ProjectiveLeadingAdmissiblePlan

charge : ∀ {n} → Heights n → ℕ
charge [] = 0
charge (zero ∷ xs) = charge xs
charge (suc a ∷ xs) = twoPower a + charge xs

private
  zero-charge : ∀ n → charge (replicate {n = n} 0) ≡ 0
  zero-charge zero = refl
  zero-charge (suc n) = zero-charge n
  zero-return : ∀ n → map predℕ (apply (replicate {n = n} 0) (replicate false)) ≡ replicate 0
  zero-return zero = refl
  zero-return (suc n) = cong (0 ∷_) (zero-return n)
  zero-top : ∀ n → charge (apply (replicate {n = n} 0) (replicate false)) ≡ cost (replicate {n = n} 0) (replicate false)
  zero-top zero = refl
  zero-top (suc n) = zero-top n

undo : ∀ {n} {xs : Heights n} {gs} → Prefix xs gs → map predℕ (apply xs gs) ≡ xs
undo (stop {n = n}) = zero-return n
undo (take {a = a} p) = cong (a ∷_) (undo p)

last-degree : ∀ {n} {xs : Heights n} {gs} → Prefix xs gs → charge (apply xs gs) ≡ cost xs gs
last-degree (stop {n = n}) = zero-top n
last-degree (take {a = a} p) = cong (twoPower a +_) (last-degree p)

recover : ∀ {n v w xs ys} → W.Admissible v → W.Admissible w → Plan n v xs → Plan n w ys → xs ≡ ys → v ≡ w
recover ad aw start start p = refl
recover {n = n} ad aw start (square {a = a} old e) p = Empty.rec (¬-<-zero (subst (0 <_) at-zero (aw .fst)))
  where at-zero = sym (Extension.square-degree e) ∙ sym (last-degree (Extension.prefix e)) ∙ cong charge (sym p) ∙ zero-charge n
recover {n = n} ad aw (square {a = a} old e) start p = Empty.rec (¬-<-zero (subst (0 <_) at-zero (ad .fst)))
  where at-zero = sym (Extension.square-degree e) ∙ sym (last-degree (Extension.prefix e)) ∙ cong charge p ∙ zero-charge n
recover ad aw (square v e) (square w f) p = cong₂ L._∷_
  (sym (Extension.square-degree e) ∙ sym (last-degree (Extension.prefix e)) ∙ cong charge p
    ∙ last-degree (Extension.prefix f) ∙ Extension.square-degree f)
  (recover (ad .snd .snd) (aw .snd .snd) v w (sym (undo (Extension.prefix e)) ∙ cong (map predℕ) p ∙ undo (Extension.prefix f)))
