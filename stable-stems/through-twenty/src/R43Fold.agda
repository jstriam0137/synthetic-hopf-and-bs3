{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43Fold where

-- On a coupled pair the secondary part folds into a single
-- summand. All cancellations here are paths of points.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (assocₖ; commₖ; rUnitₖ; lUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
open import PointwiseAdemNormalForm using (adem)
open import PointwiseAdem using (E; add)
open import R43SecondarySquare using (row)

scale : (n : ℕ) → E n → Bool → E n
scale n x false = 0ₖ n
scale n x true = x
left : E 53 → E 53 → Bool → E 53
left x t i = add 53 x (scale 53 t i)
right : E 54 → E 53 → E 54 → Bool → Bool → E 54
right y t s i j = add 54 y (add 54 (scale 54 (Sq⁺ 53 1 t) j) (scale 54 s i))

private
  infixr 22 _+_
  _+_ = add 60
  A : E 53 → E 60
  A = λ x → Sq⁺ 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 x))
  B : E 54 → E 60
  B = λ y → Sq⁺ 55 5 (Sq⁺ 54 1 y)
  C = Sq⁺ 53 7
  abstract
    swap : (a b c d : E 60) → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap a b c d = assocₖ 60 _ _ _ ∙ cong (λ z → z + d) (sym (assocₖ 60 _ _ _)
      ∙ cong (a +_) (commₖ 60 b c) ∙ assocₖ 60 _ _ _) ∙ sym (assocₖ 60 _ _ _)

    distribute : (x v : E 53) (y w : E 54) →
      row (add 53 x v) (add 54 y w) ≡ row x y + row v w
    distribute x v y w = cong₂ _+_
      (cong (Sq⁺ 56 4) (cong (Sq⁺ 54 2) (Sq⁺-additive 53 1 x v)
        ∙ Sq⁺-additive 54 2 (Sq⁺ 53 1 x) (Sq⁺ 53 1 v))
        ∙ Sq⁺-additive 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 x)) (Sq⁺ 54 2 (Sq⁺ 53 1 v)))
      (cong₂ _+_
        (cong (Sq⁺ 55 5) (Sq⁺-additive 54 1 y w) ∙ Sq⁺-additive 55 5 (Sq⁺ 54 1 y) (Sq⁺ 54 1 w))
        (Sq⁺-additive 53 7 x v) ∙ swap (B y) (B w) (C x) (C v))
      ∙ swap (A x) (A v) (B y + C x) (B w + C v)

    first : (t : E 53) (j : Bool) → Sq⁺ 54 1 (scale 54 (Sq⁺ 53 1 t) j) ≡ 0ₖ 55
    first t false = Sq⁺-zero 54 1
    first t true = adem 53 1 1 tt t

    drop : (u t : E 53) (s : E 54) (j : Bool) →
      row u (add 54 (scale 54 (Sq⁺ 53 1 t) j) s) ≡ row u s
    drop u t s j = cong (λ z → A u + Sq⁺ 55 5 z + C u) (Sq⁺-additive 54 1 _ s
      ∙ cong (λ z → add 55 z (Sq⁺ 54 1 s)) (first t j) ∙ lUnitₖ 55 _)

    trivial : row (0ₖ 53) (0ₖ 54) ≡ 0ₖ 60
    trivial = cong₂ _+_
      (cong (Sq⁺ 56 4) (cong (Sq⁺ 54 2) (Sq⁺-zero 53 1) ∙ Sq⁺-zero 54 2) ∙ Sq⁺-zero 56 4)
      (cong₂ _+_ (cong (Sq⁺ 55 5) (Sq⁺-zero 54 1) ∙ Sq⁺-zero 55 5) (Sq⁺-zero 53 7)
        ∙ rUnitₖ 60 (0ₖ 60))
      ∙ rUnitₖ 60 (0ₖ 60)

    part : (t : E 53) (s : E 54) (d : E 60) → row t s ≡ d → (i : Bool) →
      row (scale 53 t i) (scale 54 s i) ≡ scale 60 d i
    part t s d p true = p
    part t s d p false = trivial

abstract
  formula : (x : E 53) (y : E 54) (t : E 53) (s : E 54) (d : E 60) →
    row t s ≡ d → (i j : Bool) →
    row (left x t i) (right y t s i j) ≡ add 60 (row x y) (scale 60 d i)
  formula x y t s d p i j = distribute x _ y _
    ∙ cong (row x y +_) (drop (scale 53 t i) t (scale 54 s i) j ∙ part t s d p i)
