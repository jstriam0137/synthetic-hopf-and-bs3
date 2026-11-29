{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MixedMeridians where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath)
import Cubical.HITs.Join as Jn

private
  variable ℓN ℓU ℓQ : Level

triangle : {N : Type ℓN} {Q : Type ℓQ} (n : N) {u q : Q} (p : u ≡ q)
  → Jn.push n u ∙ cong Jn.inr p ≡ Jn.push n q
triangle n p = sym (Square→compPath (λ i j → Jn.push n (p i) j))
  ∙ sym (lUnit (Jn.push n (p i1)))

path : {N : Type ℓN} {U : Type ℓU} {Q : Type ℓQ}
  (view : U → Q) (q : Q) (m : (u : U) → view u ≡ q)
  → (z : Jn.join N U) → Jn.join→ (λ n → n) view z ≡ Jn.inr q
path view q m (Jn.inl n) = Jn.push n q
path view q m (Jn.inr u) = cong Jn.inr (m u)
path view q m (Jn.push n u i) j =
  compPath→Square (triangle n (m u) ∙ rUnit (Jn.push n q)) i j

normal : {N : Type ℓN} {U : Type ℓU} {Q : Type ℓQ}
  (view : U → Q) (q : Q) (m : (u : U) → view u ≡ q) (n : N)
  → path view q m (Jn.inl n) ≡ Jn.push n q
normal view q m n = refl

transverse : {N : Type ℓN} {U : Type ℓU} {Q : Type ℓQ}
  (view : U → Q) (q : Q) (m : (u : U) → view u ≡ q) (u : U)
  → path {N = N} view q m (Jn.inr u) ≡ cong Jn.inr (m u)
transverse view q m u = refl

edge : {N : Type ℓN} {U : Type ℓU} {Q : Type ℓQ}
  (view : U → Q) (q : Q) (m : (u : U) → view u ≡ q) (n : N) (u : U)
  → Square (Jn.push n q) (cong Jn.inr (m u)) (Jn.push n (view u)) refl
edge view q m n u i j = path view q m (Jn.push n u i) j

axial : {N : Type ℓN} {A : Type ℓQ} {U : Type ℓU} (a : A)
  → (z : Jn.join N U)
  → Jn.join→ (λ n → n) Jn.inr z ≡ Jn.inr (Jn.inl a)
axial a = path Jn.inr (Jn.inl a) (λ u → sym (Jn.push a u))

diagonal : {N : Type ℓN} {A : Type ℓU} {D : Type ℓQ} (d : D)
  → (z : Jn.join N A)
  → Jn.join→ (λ n → n) Jn.inl z ≡ Jn.inr (Jn.inr d)
diagonal d = path Jn.inl (Jn.inr d) (λ a → Jn.push a d)
