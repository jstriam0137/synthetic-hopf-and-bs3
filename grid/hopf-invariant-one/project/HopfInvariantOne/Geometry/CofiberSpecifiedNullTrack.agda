{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberSpecifiedNullTrack where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (assoc; rCancel; rUnit; lUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module At {ℓ : Level} {A B : Pointed ℓ} (f : A →∙ B) where
  module Q = Cof.PointedArrow f
  private
    p : Q.quotient .fst (f .fst (pt A)) ≡ Q.quotient .fst (pt B)
    p = cong (Q.quotient .fst) (f .snd)
    edge : (a : typ A) → pt Q.Cofiber ≡ Q.quotient .fst (f .fst a)
    edge a = push a
    k = edge (pt A)
    based : (Q.quotient ∘∙ f) .snd ≡ sym k
    based = assoc p (sym p) (sym k) ∙ cong (_∙ sym k) (rCancel p) ∙ sym (lUnit (sym k))
  track : (a : typ A) → cong (λ h → h .fst a) Q.quotient-null ≡ sym (edge a)
  track a = doubleCompPath≡compPath (sym (edge a)) k ((Q.quotient ∘∙ f) .snd)
    ∙ cong (sym (edge a) ∙_) (cong (k ∙_) based ∙ rCancel k) ∙ sym (rUnit (sym (edge a)))
