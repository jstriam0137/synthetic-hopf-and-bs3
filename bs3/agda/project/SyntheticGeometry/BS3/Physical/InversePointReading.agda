{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.InversePointReading where

-- Complete inverse-equivalence endpoint readings, including the
-- section/retraction triangle and a subsequent geometric vertex path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.HalfWalkReading as R

change-node : ∀ {ℓ} {X : Type ℓ} {x y z w : X}
  (p : x ≡ y) (q : x ≡ z) (a : w ≡ y) (s : y ≡ z)
  → p ∙ s ≡ q → p ∙ sym a ≡ q ∙ sym (a ∙ s)
change-node p q a s same = sym
  (cong (_∙ sym (a ∙ s)) (sym same)
    ∙ cong ((p ∙ s) ∙_) (symDistr a s)
    ∙ assoc (p ∙ s) (sym s) (sym a)
    ∙ cong (_∙ sym a) (R.cancel-end p s))

mapped-change-node : ∀ {ℓA ℓB} {A : Type ℓA} {B : Type ℓB} (f : A → B)
  {x y z : A} {w : B} (p : w ≡ f y) (q : w ≡ f z) (a : x ≡ y) (s : y ≡ z)
  → p ∙ cong f s ≡ q → p ∙ sym (cong f a) ≡ q ∙ sym (cong f (a ∙ s))
mapped-change-node f p q a s same = change-node p q (cong f a) (cong f s) same
  ∙ cong (q ∙_) (cong sym (sym (cong-∙ f a s)))

module Reading {ℓ : Level} {X Y : Type ℓ} (e : X ≃ Y) where
  module I = R.Inverse e using (point)
  abstract
    point-reading : {x : X} {y : Y} (n : e .fst x ≡ y)
      → cong (e .fst) (I.point n) ∙ secEq e y ≡ n
    point-reading {x} {y} n =
      cong (_∙ secEq e y) (cong-∙ (e .fst) (sym (retEq e x)) (cong (invEq e) n))
      ∙ sym (assoc (sym (cong (e .fst) (retEq e x))) (cong (λ y → e .fst (invEq e y)) n) (secEq e y))
      ∙ cong (sym (cong (e .fst) (retEq e x)) ∙_)
        (Square→compPath (λ i j → secEq e (n i) j))
      ∙ assoc (sym (cong (e .fst) (retEq e x))) (secEq e (e .fst x)) n
      ∙ cong (_∙ n)
        (cong (sym (cong (e .fst) (retEq e x)) ∙_) (commPathIsEq (e .snd) x)
          ∙ lCancel (cong (e .fst) (retEq e x)))
      ∙ sym (lUnit n)

    through-endpoint : {x z : X} {y : Y} (n : e .fst x ≡ y) (t : x ≡ z)
      → cong (e .fst) (sym (sym (I.point n) ∙ t)) ∙ secEq e y
        ≡ cong (e .fst) (sym t) ∙ n
    through-endpoint n t =
      cong (λ p → cong (e .fst) p ∙ secEq e _) (symDistr (sym (I.point n)) t)
      ∙ cong (_∙ secEq e _) (cong-∙ (e .fst) (sym t) (I.point n))
      ∙ sym (assoc (cong (e .fst) (sym t)) (cong (e .fst) (I.point n)) (secEq e _))
      ∙ cong (cong (e .fst) (sym t) ∙_) (point-reading n)
