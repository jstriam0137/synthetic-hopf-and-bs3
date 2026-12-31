{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaRowRealization where

-- Interpret every vertical arrow of a Toda row as a signed
-- bracket, retaining the shared defining system on adjacent triples.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; invSusp; invSusp²; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (-Π)
import HigherStems.Toda as Toda
import TodaLadder as T₁
import TodaRow as T₂
open ST using (∣_∣₂)

private
  variable A B C : Pointed₀

Null : {A B : Pointed₀} → (A →∙ B) → Type₀
Null {A} {B} f = f ≡ const∙ A B

module Bracket {A B C : Pointed₀} {n : ℕ} (f : B →∙ A) (g : C →∙ B) (h : S₊∙ (suc n) →∙ C)
  (t : Null (f ∘∙ g)) (l : Null (g ∘∙ h)) where
  module M = T₁.Three (pt A) (pt B) (fst f) (fst g) (fst h)
    (λ z i → fst (t i) z) (λ y i → fst (l i) y) using (U)
  r = Toda.Bracket.representative f g h t l
  private
    abstract
      align : M.U ≡ fst r ∘ invSusp
      align j north = snd f j
      align j south = pt A
      align j (merid x i) = (sym (λ u → fst (t u) (fst h x))
        ∙ compPath-filler (cong (fst f) (λ v → fst (l v) x)) (snd f) j) (~ i)

      collapse : fst r ∘ invSusp ≡ fst (-Π r)
      collapse j north = fst r (merid (ptSn (suc n)) (~ j))
      collapse j south = pt A
      collapse j (merid x i) = fst r
        (compPath-filler (merid x) (sym (merid (ptSn (suc n)))) j (~ i))

  abstract
    positive : M.U ∘ invSusp ≡ fst r
    positive = cong (_∘ invSusp) align ∙ funExt (λ z → cong (fst r) (invSusp² z))

    negative : M.U ≡ fst (-Π r)
    negative = align ∙ collapse

module Make {A B : Pointed₀} {c x z : ℕ}
    (d : A →∙ A) (f : B →∙ A) (g : S₊∙ (suc c) →∙ B) (h : S₊∙ (suc c) →∙ S₊∙ (suc c))
    (k : S₊∙ (suc x) →∙ S₊∙ (suc c)) (q : S₊∙ (suc z) →∙ S₊∙ (suc x))
    (p : S₊∙ (suc z) →∙ S₊∙ (suc z))
    (t : Null (d ∘∙ f)) (l : Null (f ∘∙ g))
    (r : Null (g ∘∙ h)) (s : Null (h ∘∙ k))
    (u : Null (k ∘∙ q)) (v : Null (q ∘∙ p)) where

  module J = T₂.Seven (pt A) (pt B) (ptSn (suc c))
    (fst d) (fst f) (fst g) (fst h) (ptSn (suc x)) (fst k) (fst q) (fst p)
    (λ z i → fst (t i) z) (λ z i → fst (l i) z) (λ z i → fst (r i) z)
    (λ z i → fst (s i) z) (λ z i → fst (u i) z) (λ z i → fst (v i) z) using (line)
  module L = Bracket d f g t l
  module U = Bracket f g h l r
  module V = Bracket g h k r s
  module W = Bracket h k q s u
  module R = Bracket k q p u v

  abstract
    line : T₂.Row (fst d) (fst f) (fst g) (fst h)
      (fst (suspFun∙ (fst h))) (fst (suspFun∙ (fst k))) (fst (suspFun∙ (fst q))) (fst (suspFun∙ (fst p)))
      (fst L.r) (fst (-Π U.r)) (fst V.r) (fst (-Π W.r)) (fst R.r)
    line = transport (λ i → T₂.Row (fst d) (fst f) (fst g) (fst h)
      (fst (suspFun∙ (fst h))) (fst (suspFun∙ (fst k))) (fst (suspFun∙ (fst q))) (fst (suspFun∙ (fst p)))
      (L.positive i) (U.negative i) (V.positive i) (W.negative i) (R.positive i)) J.line
