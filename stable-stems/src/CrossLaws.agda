{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossLaws where

-- The quaternionic loop laws with independently varying endpoints.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel; symDistr)
open import Cubical.Foundations.Pointed using (Pointed; typ; _≃∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import CrossLow using (Q∙; Q)
import CrossFrames

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) where
  open CrossFrames.On P e public
  private variable x y : T

  val : (c : WithUnit x) → U (fst c)
  val c = fst (snd c)
  A : WithInverse x y → Chart x y
  A = fst
  R : WithInverse x y → Chart y x
  R c = fst (snd c)
  inv : (c : WithInverse x y) → U (A c) → U (R c)
  inv c a = fst (snd (snd c) a)

  left : (c : WithUnit x) (D : Chart x y) (d : U D) →
    mul (fst c) D D (val c) d ≡ d
  left c D d = cong (invEq (snd D))
    (cong (_∙ read D d) (snd (snd c)) ∙ sym (lUnit (read D d))) ∙ retEq (snd D) d

  right : (D : Chart x y) (c : WithUnit y) (d : U D) →
    mul D (fst c) D d (val c) ≡ d
  right D c d = cong (invEq (snd D))
    (cong (read D d ∙_) (snd (snd c)) ∙ sym (rUnit (read D d))) ∙ retEq (snd D) d

  inverse-left : (i : WithInverse x y) (c : WithUnit y) (a : U (A i)) →
    mul (R i) (A i) (fst c) (inv i a) a ≡ val c
  inverse-left i c a = isoFunInjective (equivToIso (snd (fst c))) _ _
    (law (R i) (A i) (fst c) (inv i a) a ∙ cong (_∙ read (A i) a) (snd (snd (snd i) a))
      ∙ lCancel (read (A i) a) ∙ sym (snd (snd c)))

  inverse-right : (i : WithInverse x y) (c : WithUnit x) (a : U (A i)) →
    mul (A i) (R i) (fst c) a (inv i a) ≡ val c
  inverse-right i c a = isoFunInjective (equivToIso (snd (fst c))) _ _
    (law (A i) (R i) (fst c) a (inv i a) ∙ cong (read (A i) a ∙_) (snd (snd (snd i) a))
      ∙ rCancel (read (A i) a) ∙ sym (snd (snd c)))

  flip : (i : WithInverse x p) (a : U (A i)) (c : Q) →
    inv i (mul (A i) marked (A i) a c) ≡ mul marked (R i) (R i) (Imag.conjugate c) (inv i a)
  flip i a c = isoFunInjective (equivToIso (snd (R i))) _ _
    (snd (snd (snd i) (mul (A i) marked (A i) a c)) ∙ cong sym (law (A i) marked (A i) a c)
      ∙ symDistr (read (A i) a) (read marked c)
      ∙ cong₂ _∙_ (sym (Imag.conjugation c)) (sym (snd (snd (snd i) a)))
      ∙ sym (law marked (R i) (R i) (Imag.conjugate c) (inv i a)))

  factor : (D : Chart x p) (n : Neg (U D)) (d : U D) (q : Q) →
    mul D marked D d (Imag.negative q) ≡ fst (n (mul D marked D d q))
  factor D n d q = cong (mul D marked D d) (Imag.negation q)
    ∙ sym (snd (n (mul D marked D d q)))
