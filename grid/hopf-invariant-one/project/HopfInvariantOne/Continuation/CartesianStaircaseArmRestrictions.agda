{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianStaircaseArmRestrictions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Continuation.CartesianCofiberFields as Box
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Chart
import HopfInvariantOne.Geometry.NaturalSmashTotalLeftBoundary as Cell

module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) where
  module T = Chart.At f g
  module N = T.N.N
  private module L = Cell.At f g
  private
    outer = L.C₀.induced .fst
    u = T.vertex .fst
    p₀ : Path (typ T.Cell) (inl tt) (inr (inl tt))
    p₀ = push (inl tt)
    vpath : (b : typ B) (c : typ C) → Path (typ T.Cell) (inr (inl tt)) (inr (inr (inr (b , g .fst c))))
    vpath b c i = inr (push (inr (b , c)) i)

  horizontal-cap : (a : typ A) (d : typ D) →
    cong u (push (inl (a , d))) ≡ push (inr (inr (a , d)))
  horizontal-cap a d = cong (cong outer) (sym (rUnit (push (inl (inr (a , d))))))
    ∙ sym (rUnit _)

  vertical-cap : (b : typ B) (c : typ C) →
    cong u (push (inr (b , c))) ≡ p₀ ∙ vpath b c
  vertical-cap b c = cong (cong outer) (sym (rUnit (push (inr (inr (b , c))))))

  -- On the right incident vertex the outer cone apex is retained.
  module IncreaseRight {E : Pointed₀} (h : D →∙ E) where
    private module X = Box.At (f .fst) (h .fst)
    into : X.Latch → typ T.X.X.total
    into (inl _) = inl tt
    into (inr z) = inr z
    into (push z i) = push (inl z) i

    native : X.Latch → typ T.Cell
    native (inl _) = inl tt
    native (inr z) = inr (inr (inr z))
    native (push z i) = push (inr (inr z)) i
    square : (z : X.Latch) → u (into z) ≡ native z
    square (inl _) = refl
    square (inr _) = refl
    square (push (a , d) i) j = horizontal-cap a d j i

  -- On the left incident vertex the inner cone apex is retained.
  module IncreaseLeft {E : Pointed₀} (h : B →∙ E) where
    private module X = Box.At (h .fst) (g .fst)
    into : X.Latch → typ T.X.X.total
    into (inl z) = inr z
    into (inr _) = inl tt
    into (push z i) = push (inr z) (~ i)

    native : X.Latch → typ T.Cell
    native (inl z) = inr (inr (inr z))
    native (inr _) = inr (inl tt)
    native (push z i) = inr (push (inr z) (~ i))

    private
      cap : (b : typ B) (c : typ C) →
        PathP (λ i → u (push (inr (b , c)) (~ i)) ≡ inr (push (inr (b , c)) (~ i))) refl p₀
      cap b c = subst (λ e → PathP (λ i → e (~ i) ≡ q (~ i)) refl p₀)
        (sym (vertical-cap b c)) (λ i j → compPath-filler' p₀ q (~ j) (~ i))
        where
        q : Path (typ T.Cell) (inr (inl tt)) (inr (inr (inr (b , g .fst c))))
        q = vpath b c

    square : (z : X.Latch) → u (into z) ≡ native z
    square (inl _) = refl
    square (inr _) = p₀
    square (push (b , c) i) = cap b c i
