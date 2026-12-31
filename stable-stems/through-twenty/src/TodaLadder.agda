{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaLadder where

-- A coherent system of pairwise shuffles between overlapping
-- Toda representatives. The square for each five-letter word
-- has the same sides as the two neighbouring squares, up to
-- reflection of the suspension coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; invSusp)

private
  -- Follow p backwards and q forwards, each to a prescribed
  -- height. At height zero on either leg we need the other leg
  -- to compute strictly.
  route : {A : Type₀} {x y z : A} (p : x ≡ y) (q : x ≡ z) (i j k : I) → A
  route p q i j k = hfill
    (λ t → λ { (k = i0) → p t ; (k = i1) → q j
             ; (j = i0) → p (t ∧ ~ k) }) (inS (q (j ∧ k))) i

module Three {A B C D : Type₀} (a : A) (b : B)
    (f : B → A) (g : C → B) (h : D → C)
    (t : (z : C) → f (g z) ≡ a) (l : (y : D) → g (h y) ≡ b) where

  face : D → I → I → I → A
  face y i j m = route (cong f (l y)) (t (h y)) j i m

  U : Susp D → A
  U north = f b
  U south = a
  U (merid y m) = face y i1 i1 m

module Four {A B C D X : Type₀} (a : A) (b : B) (c : C)
    (f : B → A) (g : C → B) (h : D → C) (k : X → D)
    (t : (z : C) → f (g z) ≡ a) (l : (y : D) → g (h y) ≡ b)
    (r : (x : X) → h (k x) ≡ c) where

  module F = Three a b f g h t l
  module G = Three b c g h k l r
  open F public using (U)

  V : Susp X → B
  V x = G.U (invSusp x)

  step₀ : X → I → I → I → I → I → A
  step₀ x i j o m n = hfill
    (λ w → λ { (m = i0) → f (l (k x) j)
             ; (m = i1) → t (r x (o ∧ ~ n)) (w ∧ n)
             ; (n = i0) → f (G.face x j o (~ m))
             ; (n = i1) → F.face (k x) w j m
             ; (o = i0) → F.face (k x) (w ∧ n) j m })
    (inS (f (G.face x j (o ∧ ~ n) (~ m)))) i

  step : X → I → I → I → I → I → A
  step x i j o m n = hfill
    (λ w → λ { (m = i0) → f (l (k x) j)
             ; (m = i1) → t (r x (o ∧ (~ n ∨ w))) n
             ; (n = i0) → f (G.face x j o (~ m))
             ; (n = i1) → F.face (k x) i1 j m
             ; (o = i0) → F.face (k x) n j m })
    (inS (step₀ x i1 j o m n)) i

  before : (x : Susp X) → f (V x) ≡ U (suspFun k x)
  before north = refl
  before south = t c
  before (merid x m) n = step x i1 i1 i1 m n

module Five {A B C D X Z : Type₀} (a : A) (b : B) (c : C) (d : D)
    (f : B → A) (g : C → B) (h : D → C) (k : X → D) (p : Z → X)
    (t : (z : C) → f (g z) ≡ a) (l : (y : D) → g (h y) ≡ b)
    (r : (x : X) → h (k x) ≡ c) (s : (z : Z) → k (p z) ≡ d) where

  module L = Four a b c f g h k t l r
  module R = Four b c d g h k p l r s
  open L public using (U; V; before)
  W = R.G.U

  after : (z : Susp Z) → V (suspFun p z) ≡ g (W z)
  after north = sym (l d)
  after south = refl
  after (merid z m) n = R.step z i1 i1 i1 (~ m) (~ n)

  private
    module At (z : Z) where
      x = p z
      y = k x
      contract : I → I → I → Susp D
      contract w m v = hfill
        (λ j → λ { (m = i0) → merid (s z j) v
                 ; (m = i1) → south
                 ; (v = i0) → merid y m
                 ; (v = i1) → south })
        (inS (merid y (m ∨ v))) w

      -- Start with the last homotopy at height zero. Fill first
      -- in the height of the first homotopy, then straighten the
      -- far face so that it can be shared with the next square.
      initial : I → I → I → A
      initial m u v = hcomp
        (λ i → λ { (u = i0) → f (L.G.face x (~ v) i1 (~ m))
                 ; (v = i0) → L.step₀ x i i1 i1 m u
                 ; (u = i1) → L.F.face y i i1 (m ∨ v)
                 ; (v = i1) → t (r x (m ∧ ~ u)) (i ∧ u)
                 ; (m = i0) → L.F.face y (i ∧ u) i1 v
                 ; (m = i1) → t (r x (~ u)) (i ∧ u) })
        (f (L.G.face x (~ v) (~ u) (~ m)))

      straighten : I → I → I → A
      straighten m u v = hcomp
        (λ i → λ { (u = i0) → f (L.G.face x (~ v) i1 (~ m))
                 ; (v = i0) → L.step x i i1 i1 m u
                 ; (u = i1) → L.F.face y i1 i1 (m ∨ v)
                 ; (v = i1) → t (r x (m ∧ (~ u ∨ i))) u
                 ; (m = i0) → L.F.face y u i1 v
                 ; (m = i1) → t (r x (~ u ∨ i)) u })
        (initial m u v)

      paste : I → I → I → A
      paste m u v = hcomp
        (λ w → λ { (u = i0) → f (R.step z i1 i1 w (~ m) (~ v))
                 ; (v = i0) → L.step x i1 i1 i1 m u
                 ; (u = i1) → U (contract w m v)
                 ; (v = i1) → t (R.G.face z i1 w m) u
                 ; (m = i0) → L.F.face (s z w) u i1 v
                 ; (m = i1) → t c u })
        (straighten m u v)

  end : (z : Susp Z) → suspFun k (suspFun p z) ≡ south
  end north = merid d
  end south = refl
  end (merid z m) n = At.contract z i1 m n

  square : (z : Susp Z) → Square (cong f (after z)) (cong U (end z))
    (before (suspFun p z)) (t (W z))
  square north u v = L.F.face d u i1 v
  square south u v = t c u
  square (merid z m) u v = At.paste z m u v
