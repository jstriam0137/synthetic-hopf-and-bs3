{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HalfSmashAxisHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (∙Π; 1Π; ∙Π-rUnit; ∙Π-lUnit; ∙Π∘∙)

module Axes (X Y : Pointed₀) (n : ℕ) where
  S = S₊∙ (suc n)
  XY = X ×∙ Y
  W = P.cofib∙ (λ (x : typ X) → x , pt Y)
  q : XY →∙ W
  q = P.inr , sym (P.push (pt X))

  pair : {A B : Pointed₀} → (S →∙ A) → (S →∙ B) → S →∙ (A ×∙ B)
  fst (pair a b) v = fst a v , fst b v
  snd (pair a b) i = snd a i , snd b i

  private
    component : {T : Pointed₀} (h : typ XY → typ T) → (f : S →∙ XY) → S →∙ (typ T , h (pt XY))
    component h f = (λ x → h (fst f x)) , cong h (snd f)
    natural : {T : Pointed₀} (h : typ XY → typ T) (f g : S →∙ XY) →
      component {T} h (∙Π f g) ≡ ∙Π (component {T} h f) (component {T} h g)
    natural {T} h f g = adjust (∙Π f g) ∙ ∙Π∘∙ n f g (h , refl)
      ∙ cong₂ ∙Π (sym (adjust f)) (sym (adjust g))
      where
      adjust : (u : S →∙ XY) → component {T} h u ≡ (h , refl) ∘∙ u
      adjust u = ΣPathP (refl , rUnit (cong h (snd u)))

    split : (a : S →∙ X) (b : S →∙ Y) →
      ∙Π (pair a 1Π) (pair 1Π b) ≡ pair a b
    split a b i = pair (left i) (right i)
      where
      left = natural {X} fst (pair a 1Π) (pair 1Π b) ∙ ∙Π-rUnit a
      right = natural {Y} snd (pair a 1Π) (pair 1Π b) ∙ ∙Π-lUnit b

    axis : X →∙ XY
    axis = (λ x → x , pt Y) , refl
    q-axis : q ∘∙ axis ≡ const∙ X W
    q-axis = ΣPathP (refl , sym (lUnit (snd q))) ∙ null
      where
      null : (fst (q ∘∙ axis) , snd q) ≡ const∙ X W
      fst (null i) x = P.push x (~ i)
      snd (null i) j = P.push (pt X) (~ (i ∨ j))

    zero : (a : S →∙ X) → q ∘∙ pair a 1Π ≡ 1Π
    zero a = cong (q ∘∙_) (ΣPathP (refl , rUnit (cong (fst axis) (snd a))))
      ∙ sym (∘∙-assoc q axis a) ∙ cong (_∘∙ a) q-axis
      ∙ ΣPathP (refl , sym (rUnit refl))

  pair-splits : (a : S →∙ X) (b : S →∙ Y) → ∙Π (pair a 1Π) (pair 1Π b) ≡ pair a b
  pair-splits = split

  -- On any suspension sphere the two coordinate axes add to the joint map.
  -- Collapsing X × {y₀} therefore removes the entire X coordinate.
  erase-first : (a : S →∙ X) (b : S →∙ Y) →
    q ∘∙ pair a b ≡ q ∘∙ pair 1Π b
  erase-first a b = cong (q ∘∙_) (sym (split a b))
    ∙ ∙Π∘∙ n (pair a 1Π) (pair 1Π b) q
    ∙ cong (λ u → ∙Π u (q ∘∙ pair 1Π b)) (zero a)
    ∙ ∙Π-lUnit (q ∘∙ pair 1Π b)

-- The horizontal attaching map can have an arbitrary first value at north.
-- Choosing that value as the point of S² produces the untruncated ordinary path.
open import Cubical.HITs.Sn using (S₊; ptSn)
horizontal : (L : Pointed₀) (a : S₊ 3 → S₊ 2) (b : S₊ 3 → typ L) (p : b (ptSn 3) ≡ pt L)
  → let Q = P.cofib (λ (x : S₊ 2) → x , pt L) in
    Path (S₊ 3 → Q) (λ k → P.inr (a k , b k)) (λ k → P.inr (a (ptSn 3) , b k))
horizontal L a b p = cong fst (Axes.erase-first (S₊ 2 , a (ptSn 3)) L 2 (a , refl) (b , p))
