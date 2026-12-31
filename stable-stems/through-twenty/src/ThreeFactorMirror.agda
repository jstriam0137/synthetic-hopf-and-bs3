{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeFactorMirror where

-- Put the three letters on separate join coordinates. The two
-- outer maps may be unrelated. Nullhomotopies on the two adjacent
-- pairs suffice for the whole comparison, without a choice of sign.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import TrackDifference using (_∼_)

private module TripleJoinSquare where
  -- The two disjoint actions on a triple join commute coherently
  -- with its associator. This lets a nullhomotopy on the last two
  -- factors act naturally on the first factor.
  open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
  open import Cubical.HITs.Join using (join; inl; inr; push; join→; joinAssocDirect)
  import NaturalSquare

  L R : Type₀ → Type₀ → Type₀ → Type₀
  L A B C = join (join A B) C
  R A B C = join A (join B C)

  back : (A B C : Type₀) → R A B C ≃ L A B C
  back A B C = invEquiv joinAssocDirect

  private
    module Cell {A B C : Type₀} (a : A) (b : B) (c : C) (i j : I) where
      φ = i ∨ ~ i ∨ j ∨ ~ j
      u : I → Partial φ (L A B C)
      u k (i = i0) = push (inl a) c (j ∧ ~ k)
      u k (i = i1) = push (inr b) c j
      u k (j = i0) = inl (push a b i)
      u k (j = i1) = push (inl a) c (i ∨ ~ k)

      z : L A B C
      z = push (push a b i) c j

      face₀ : I → L A B C
      face₀ = hfill u (inS z)

      relate : {X : Type₀} (f : L A B C → X) (r : I) →
        f (face₀ r) ≡ hfill (λ t o → f (u t o)) (inS (f z)) r
      relate f r k = hfill
        (λ t → λ { (k = i0) → f (face₀ t)
                 ; (k = i1) → hfill (λ t' o → f (u t' o)) (inS (f z)) t
                 ; (i = i0) → f (u t 1=1) ; (i = i1) → f (u t 1=1)
                 ; (j = i0) → f (u t 1=1) ; (j = i1) → f (u t 1=1) }) (inS (f z)) r

  module Map {A B C A' B' C' : Type₀} (f : A → A') (g : B → B') (h : C → C') where
    left = join→ (join→ f g) h
    right = join→ f (join→ g h)

    along : (left ∘ fst (back A B C)) ∼ (fst (back A' B' C') ∘ right)
    along (inl a) = refl
    along (inr (inl b)) = refl
    along (inr (inr c)) = refl
    along (inr (push b c j)) = refl
    along (push a (inl b) i) = refl
    along (push a (inr c) i) = refl
    along (push a (push b c j) i) = Cell.relate a b c i j left i1

  module With {A A' B B' C C' : Type₀} (f : A → A') (g : B → B') (h : C → C') where
    module P = Map f (idfun B) (idfun C)
    module Q = Map f (idfun B') (idfun C')
    module H₀ = Map (idfun A') g h
    module H₁ = Map (idfun A) g h

    left : (Q.left ∘ H₁.left) ∼ (H₀.left ∘ P.left)
    left (inl (inl a)) = refl
    left (inl (inr b)) = refl
    left (inl (push a b i)) = refl
    left (inr c) = refl
    left (push (inl a) c j) = refl
    left (push (inr b) c j) = refl
    left (push (push a b i) c j) = refl

    right : (Q.right ∘ H₁.right) ∼ (H₀.right ∘ P.right)
    right (inl a) = refl
    right (inr (inl b)) = refl
    right (inr (inr c)) = refl
    right (inr (push b c j)) = refl
    right (push a (inl b) i) = refl
    right (push a (inr c) i) = refl
    right (push a (push b c j) i) = refl

    private
      module At (a : A) (b : B) (c : C) (i j : I) where
        module X = Cell a b c i j
        module P₀ = Cell (f a) b c i j
        module Q₀ = Cell a (g b) (h c) i j
        module D = Cell (f a) (g b) (h c) i j

        side : (r : I) → Q.left (H₁.left (X.face₀ r)) ≡ D.face₀ r
        side r = left (X.face₀ r) ∙ cong H₀.left (X.relate P.left r) ∙ P₀.relate H₀.left r

        other : (r : I) → Q.left (H₁.left (X.face₀ r)) ≡ D.face₀ r
        other r = cong Q.left (X.relate H₁.left r) ∙ Q₀.relate Q.left r ∙ refl

        face : side i1 ≡ other i1
        face k t = hcomp
          (λ r → λ { (k = i0) → side r t
                   ; (k = i1) → other r t
                   ; (t = i0) → Q.left (H₁.left (X.face₀ r))
                   ; (t = i1) → D.face₀ r
                   ; (i = i0) → side r t ; (i = i1) → side r t
                   ; (j = i0) → side r t ; (j = i1) → side r t })
          (side i0 t)

    abstract
      cube : (x : R A B C) →
        left (fst (back A B C) x) ∙ cong H₀.left (P.along x) ∙ H₀.along (P.right x)
        ≡ cong Q.left (H₁.along x) ∙ Q.along (H₁.right x) ∙ cong (fst (back A' B' C')) (right x)
      cube (inl a) = refl
      cube (inr (inl b)) = refl
      cube (inr (inr c)) = refl
      cube (inr (push b c j)) = refl
      cube (push a (inl b) i) = refl
      cube (push a (inr c) i) = refl
      cube (push a (push b c j) i) = At.face a b c i j

open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit; assoc)
open import Cubical.HITs.Join using (join; inl; inr; push; join→)
open TripleJoinSquare using (L; R; back; module With)
open import TodaMirror using (Mirror)
import NaturalSquare
import JoinRow

module At {A A' B B' C C' : Type₀} (f : A → A') (d : B → B') (g : C → C')
  (u : join A' B') (v : C')
  (p : join→ f d ∼ (λ _ → u)) (q : join→ d g ∼ (λ _ → inr v)) where

  private module J = With f d g
  F = J.Q.left
  K = J.P.left
  H : L A' B' C → L A' B' C'
  H = join→ (idfun _) g
  G : L A B C → L A B C'
  G = join→ (idfun _) g
  D : L A B C' → L A B' C'
  D = join→ (join→ (idfun _) d) (idfun _)
  E : L A' B C → L A' B' C
  E = join→ (join→ (idfun _) d) (idfun _)

  private
    module Pair (X : Type₀) where
      move : (z : R X B C) →
        join→ (idfun _) (join→ d g) z ≡ join→ (idfun X) (λ _ → inr v) z
      move (inl a) = refl
      move (inr y) i = inr (q y i)
      move (push a y j) i = push a (q y i) j

      stop : (z : R X B C) → join→ (idfun X) (λ _ → inr {A = B'} v) z ≡ inr (inr v)
      stop (inl a) = push a (inr v)
      stop (inr y) = refl
      stop (push a y j) i = push a (inr v) (j ∨ i)

      end : (z : R X B C) → join→ (idfun X) (join→ d g) z ≡ inr (inr v)
      end z = move z ∙ stop z

    module I = Pair A
    module O = Pair A'

    id-join : {X Y : Type₀} (z : join X Y) → z ≡ join→ (idfun _) (idfun _) z
    id-join (inl x) = refl
    id-join (inr y) = refl
    id-join (push x y i) = refl

    fix : (z : R A B C) →
      PathP (λ i → join→ f (λ z → id-join z i) (J.H₁.right z) ≡ inr (inr v))
        (cong (join→ f (idfun _)) (I.end z)) (cong J.Q.right (I.end z))
    fix z i = cong (join→ f (λ y → id-join y i)) (I.end z)

    square : (z : R A B C) → J.right z ∙ O.end (J.P.right z) ≡ cong J.Q.right (I.end z)
    square (inl x) = sym (lUnit _) ∙ sym (cong-∙ (join→ f (idfun _)) (I.move (inl x)) (I.stop (inl x))) ∙ fix (inl x)
    square (inr (inl y)) = sym (lUnit _) ∙ sym (cong-∙ (join→ f (idfun _)) (I.move (inr (inl y))) (I.stop (inr (inl y)))) ∙ fix (inr (inl y))
    square (inr (inr z)) = sym (lUnit _) ∙ sym (cong-∙ (join→ f (idfun _)) (I.move (inr (inr z))) (I.stop (inr (inr z)))) ∙ fix (inr (inr z))
    square (inr (push y z i)) = sym (lUnit _) ∙ sym (cong-∙ (join→ f (idfun _)) (I.move (inr (push y z i))) (I.stop (inr (push y z i)))) ∙ fix (inr (push y z i))
    square (push x (inl y) j) = sym (lUnit _) ∙ sym (cong-∙ (join→ f (idfun _)) (I.move (push x (inl y) j)) (I.stop (push x (inl y) j))) ∙ fix (push x (inl y) j)
    square (push x (inr z) j) = sym (lUnit _) ∙ sym (cong-∙ (join→ f (idfun _)) (I.move (push x (inr z) j)) (I.stop (push x (inr z) j))) ∙ fix (push x (inr z) j)
    square (push x (push y z i) j) = sym (lUnit _) ∙ sym (cong-∙ (join→ f (idfun _)) (I.move (push x (push y z i) j)) (I.stop (push x (push y z i) j))) ∙ fix (push x (push y z i) j)

    module N = NaturalSquare.Transfer
      J.H₀.left J.H₁.left J.P.left J.Q.left J.H₀.right J.H₁.right J.P.right J.Q.right
      (back A' B C) (back A B C) (fst (back A' B' C')) (fst (back A B' C'))
      J.left J.right J.P.along J.Q.along J.H₀.along J.H₁.along J.cube
      (inr (inr v)) O.end I.end square

    bridge : (F ∘ D ∘ G) ∼ (H ∘ E ∘ K)
    bridge (inl (inl x)) = refl
    bridge (inl (inr y)) = refl
    bridge (inl (push x y i)) = refl
    bridge (inr z) = refl
    bridge (push (inl x) z j) = refl
    bridge (push (inr y) z j) = refl
    bridge (push (push x y i) z j) = refl
    r : (D ∘ G) ∼ (λ _ → inr v)
    r (inl (inl x)) = N.high (inl (inl x))
    r (inl (inr y)) = N.high (inl (inr y))
    r (inl (push x y i)) = N.high (inl (push x y i))
    r (inr z) = N.high (inr z)
    r (push (inl x) z j) = N.high (push (inl x) z j)
    r (push (inr y) z j) = N.high (push (inr y) z j)
    r (push (push x y i) z j) = N.high (push (push x y i) z j)
    t : (H ∘ E) ∼ (λ _ → inr v)
    t (inl (inl x)) = N.low (inl (inl x))
    t (inl (inr y)) = N.low (inl (inr y))
    t (inl (push x y i)) = N.low (inl (push x y i))
    t (inr z) = N.low (inr z)
    t (push (inl x) z j) = N.low (push (inl x) z j)
    t (push (inr y) z j) = N.low (push (inr y) z j)
    t (push (push x y i) z j) = N.low (push (push x y i) z j)
    natural : (w : L A B C) → bridge w ∙ t (K w) ≡ cong F (r w)
    natural (inl (inl x)) = N.result (inl (inl x)) ∙ sym (rUnit _)
    natural (inl (inr y)) = N.result (inl (inr y)) ∙ sym (rUnit _)
    natural (inl (push x y i)) = N.result (inl (push x y i)) ∙ sym (rUnit _)
    natural (inr z) = N.result (inr z) ∙ sym (rUnit _)
    natural (push (inl x) z j) = N.result (push (inl x) z j) ∙ sym (rUnit _)
    natural (push (inr y) z j) = N.result (push (inr y) z j) ∙ sym (rUnit _)
    natural (push (push x y i) z j) = N.result (push (push x y i) z j) ∙ sym (rUnit _)

    at-left : (join→ f (idfun _) ∘ join→ (idfun _) d) ∼ (λ _ → u)
    at-left (inl a) = p (inl a)
    at-left (inr b) = p (inr b)
    at-left (push a b i) = p (push a b i)
    at-right : (join→ (idfun _) d ∘ join→ f (idfun _)) ∼ (λ _ → u)
    at-right (inl a) = p (inl a)
    at-right (inr b) = p (inr b)
    at-right (push a b i) = p (push a b i)

    module M = JoinRow.Raw (join→ f (idfun _)) (join→ (idfun _) d) u at-left
    module P = JoinRow.Raw (join→ (idfun _) d) (join→ f (idfun _)) u at-right
    under = M.row C'
    upper = P.row C
    pass : (w : L A B C) → under (G w) ≡ bridge w ∙ cong H (upper w) ∙ refl
    pass (inl (inl x)) = sym (cong-∙ H (P.move C (inl (inl x))) (P.stop C (inl (inl x)))) ∙ rUnit _ ∙ lUnit _
    pass (inl (inr y)) = sym (cong-∙ H (P.move C (inl (inr y))) (P.stop C (inl (inr y)))) ∙ rUnit _ ∙ lUnit _
    pass (inl (push x y i)) = sym (cong-∙ H (P.move C (inl (push x y i))) (P.stop C (inl (push x y i)))) ∙ rUnit _ ∙ lUnit _
    pass (inr z) = sym (cong-∙ H (P.move C (inr z)) (P.stop C (inr z))) ∙ rUnit _ ∙ lUnit _
    pass (push (inl x) z j) = sym (cong-∙ H (P.move C (push (inl x) z j)) (P.stop C (push (inl x) z j))) ∙ rUnit _ ∙ lUnit _
    pass (push (inr y) z j) = sym (cong-∙ H (P.move C (push (inr y) z j)) (P.stop C (push (inr y) z j))) ∙ rUnit _ ∙ lUnit _
    pass (push (push x y i) z j) = sym (cong-∙ H (P.move C (push (push x y i) z j)) (P.stop C (push (push x y i) z j))) ∙ rUnit _ ∙ lUnit _

    turn = sym (push u v)

  abstract
    result : Mirror F D G H E K
    result = record
      { a = inl u ; b = inr v ; c = inl u ; u = turn ; v = refl
      ; l = under ; r = r ; t = λ z → t z ∙ turn ; s = upper ; bridge = bridge
      ; side = pass ; other = λ z → cong (_∙ turn) (sym (natural z)) ∙ sym (assoc _ _ _) }

-- In applications we have nullhomotopies of the two joins, with
-- arbitrary centres. The point c lets us move the second centre to
-- inr (g c). No path between the two chosen centres is needed.
module Adjacent where
  private
    variable A B C D : Type₀

  Null : (A → B) → Type₀
  Null {B = B} f = Σ[ b ∈ B ] f ∼ (λ _ → b)

  -- Factor a join map in either order before changing coordinates.
  split-left : (f : A → B) (g : C → D) →
    join→ f g ≡ join→ f (idfun D) ∘ join→ (idfun A) g
  split-left f g = funExt λ { (inl x) → refl ; (inr y) → refl ; (push x y i) → refl }

  split-right : (f : A → B) (g : C → D) →
    join→ f g ≡ join→ (idfun B) g ∘ join→ f (idfun C)
  split-right f g = funExt λ { (inl x) → refl ; (inr y) → refl ; (push x y i) → refl }

  abstract
    joined : {A A' B B' C C' : Type₀} (f : A → A') (d : B → B') (g : C → C') (c : C) →
      Null (join→ f d) → Null (join→ d g) →
      Mirror (join→ (join→ f (idfun B')) (idfun C'))
             (join→ (join→ (idfun A) d) (idfun C'))
             (join→ (idfun _) g) (join→ (idfun _) g)
             (join→ (join→ (idfun A') d) (idfun C))
             (join→ (join→ f (idfun B)) (idfun C))
    joined f d g c (u , l) (_ , r) =
      At.result f d g u (g c) l (λ z → r z ∙ sym (r (inr c)))
