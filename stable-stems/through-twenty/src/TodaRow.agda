{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaRow where

-- A common format for the three squares in a seven-letter word
-- and for the three naturality squares of a scalar operation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (Square→compPath; compPathl-cancel)
open import Cubical.HITs.Susp using (Susp; north; south; merid; invSusp; invSusp²; suspFun)
open import TrackDifference using (_∼_; _＊_; _◁ᵗ_; _▷ᵗ_; rev)
import TodaLadder as T

record Fits {A B C D X Z : Type₀} (f : B → A) (g : C → B)
  (k : X → D) (q : Z → X) (U : D → A) (V : X → B) (W : Z → C)
  (l : (f ∘ V) ∼ (U ∘ k)) (r : (g ∘ W) ∼ (V ∘ q)) : Type₀ where
  field
    a : A
    d : D
    low : (f ∘ g) ∼ (λ _ → a)
    high : (k ∘ q) ∼ (λ _ → d)
    pole : U d ≡ a
    commutes : ((f ◁ᵗ r) ＊ (l ▷ᵗ q) ＊ (U ◁ᵗ high) ＊ (λ _ → pole)) ≡ (low ▷ᵗ W)

record Row {A B C D X Z : Type₀}
  (d : A → A) (f : B → A) (g : C → B) (e : C → C)
  (h : D → D) (k : X → D) (q : Z → X) (p : Z → Z)
  (L U : D → A) (V : X → B) (W R : Z → C) : Type₀ where
  field
    first : (d ∘ U) ∼ (L ∘ h)
    second : (f ∘ V) ∼ (U ∘ k)
    third : (g ∘ W) ∼ (V ∘ q)
    last : (e ∘ R) ∼ (W ∘ p)
    left : Fits d f h k L U V first second
    center : Fits f g k q U V W second third
    right : Fits g e q p V W R third last

open Fits
private
  abstract
    solve : {A : Type₀} {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : a ≡ d) →
      Square (sym p) r q s → p ∙ q ∙ r ∙ refl ≡ s
    solve p q r s h = cong (p ∙_) (cong (q ∙_) (sym (rUnit r)) ∙ Square→compPath h) ∙ compPathl-cancel p s

module Five {A B C D X Z : Type₀} (a : A) (b : B) (c : C) (d : D)
    (f : B → A) (g : C → B) (h : D → C) (k : X → D) (p : Z → X)
    (t : (z : C) → f (g z) ≡ a) (l : (y : D) → g (h y) ≡ b)
    (r : (x : X) → h (k x) ≡ c) (s : (z : Z) → k (p z) ≡ d) where
  module M = T.Five a b c d f g h k p t l r s
  open M
  open M.L using (module F; module G)
  forward : Fits f g (suspFun k) (suspFun p) U V W before (rev after)
  Fits.a forward = a
  Fits.d forward = south
  low forward = t
  high forward = end
  pole forward = refl
  commutes forward = funExt λ z → solve _ _ _ _ (square z)

  turn : (x : Susp X) → f (G.U x) ≡ U (invSusp (suspFun k x))
  turn north = t c
  turn south = refl
  turn (merid x m) n = L.step x i1 i1 i1 (~ m) n

  back : (z : Susp Z) → suspFun k (suspFun p z) ≡ north
  back north = refl
  back south = sym (merid d)
  back (merid z m) v = invSusp (end (merid z (~ m)) v)

  edge : (z : Susp Z) → U (invSusp (suspFun k (suspFun p z))) ≡ a
  edge north = refl
  edge south = cong U (merid d)
  edge (merid z m) = cong U (end (merid z (~ m)))

  same : (z : Susp Z) → edge z ≡ cong (U ∘ invSusp) (back z)
  same north = refl
  same south = refl
  same (merid z m) i v = U (invSusp² (end (merid z (~ m)) v) (~ i))

  rotated : (z : Susp Z) → Square (cong f (sym (R.before z))) (edge z)
    (turn (suspFun p z)) (t (W (invSusp z)))
  rotated north = square south
  rotated south = square north
  rotated (merid z m) = square (merid z (~ m))

  backward : Fits f g (suspFun k) (suspFun p) (U ∘ invSusp) G.U (W ∘ invSusp) turn R.before
  Fits.a backward = a
  Fits.d backward = north
  low backward = t
  high backward = back
  pole backward = refl
  commutes backward = funExt λ z → cong (λ w → cong f (R.before z) ∙ turn (suspFun p z) ∙ w ∙ refl)
    (sym (same z)) ∙ solve _ _ _ _ (rotated z)

module Seven {A B C : Type₀} (a : A) (b : B) (c : C)
    (d : A → A) (f : B → A) (g : C → B) (h : C → C)
    {X Z : Type₀} (k₀ : X) (k : X → C) (q : Z → X) (p : Z → Z)
    (t : (d ∘ f) ∼ (λ _ → a)) (l : (f ∘ g) ∼ (λ _ → a))
    (r : (g ∘ h) ∼ (λ _ → b)) (s : (h ∘ k) ∼ (λ _ → c))
    (u : (k ∘ q) ∼ (λ _ → c)) (v : (q ∘ p) ∼ (λ _ → k₀))
    where
  module L = Five a a b c d f g h k t l r s
  module M = Five a b c c f g h k q l r s u
  module R = Five b c c k₀ g h k q p r s u v

  line : Row d f g h (suspFun h) (suspFun k) (suspFun q) (suspFun p)
    (L.M.U ∘ invSusp) M.M.U M.M.V M.M.W (R.M.W ∘ invSusp)
  Row.first line = L.turn
  Row.second line = M.M.before
  Row.third line = R.turn
  Row.last line = R.M.R.before
  Row.left line = L.backward
  Row.center line = subst {x = rev M.M.after} {y = R.turn} (Fits f g (suspFun k) (suspFun q) M.M.U M.M.V M.M.W M.M.before)
    (funExt λ { north → refl ; south → refl ; (merid z m) → refl }) M.forward
  Row.right line = R.backward
