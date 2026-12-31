{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReflectionNorm where

-- A reflection-equivariant homotopy on a triple loop can be
-- traversed twice with opposite signs. The two traversals cancel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (compPathr-isEquiv; flipSquare; sym≡flipSquare)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel)
open import Cubical.Foundations.Equiv using (fiber; isEquiv)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Homotopy.Loopspace using (Ω; EH; EH-α-refl; EH-refl-β)

private
  module _ {X : Type₀} where
    D : {x y z : X} → (a : x ≡ y) (b : y ≡ z) → Square a b a b
    D {x} {y} {z} a b i j = hcomp (λ k → λ
      { (i = i0) → a (j ∨ ~ k)
      ; (i = i1) → b (j ∧ k)
      ; (j = i0) → a (i ∨ ~ k)
      ; (j = i1) → b (i ∧ k) })
      y

    turn : {x y : X} {a : x ≡ y} {b : y ≡ x} →
      Square b a b a → Square (sym b) (sym a) a b
    turn s i j = s (~ j) i

  module _ {X : Type₀} {x : X} where
    origin : turn (D (refl {x = x}) refl) ≡ D refl refl
    origin = cong turn (sym fixed) ∙ fixed
      where
      fixed : Path (Square refl refl refl refl) (λ i j → x) (D refl refl)
      fixed s i j = hfill (λ k → λ
        { (i = i0) → x ; (i = i1) → x
        ; (j = i0) → x ; (j = i1) → x })
        (inS x) s

    same : {y : X} (a : x ≡ y) → turn (D (sym a) a) ≡ D a (sym a)
    same = J (λ y a → turn (D (sym a) a) ≡ D a (sym a)) origin

    twisted : {y : X} (a : x ≡ y) {b : y ≡ x} (p : sym a ≡ b) →
      PathP (λ i → Square (sym (p (~ i))) (p i) a b) (turn (D b a)) (D a b)
    twisted a = J (λ b p → PathP (λ i → Square (sym (p (~ i))) (p i) a b)
      (turn (D b a)) (D a b)) (same a)

module _ (Y : Pointed₀) where
  private
    Z = typ (Ω Y)
    e = pt (Ω Y)
    L = e ≡ e
    O = Square {a₀₀ = e} refl refl refl refl

    add : {l r b t : L} → O → Square l r b t → Square l r b t
    add u s i j = hcomp (λ k → λ
      { (i = i0) → lUnit (s i0 j) (~ k)
      ; (i = i1) → lUnit (s i1 j) (~ k)
      ; (j = i0) → lUnit (s i i0) (~ k)
      ; (j = i1) → lUnit (s i i1) (~ k) })
      (u i j ∙ s i j)

    shift : {a : L} (u : O) (s : Square a a a a) →
      add u (turn s) ≡ turn (add u s)
    shift u s = cong (λ z → add z (turn s)) (sym≡flipSquare (sym u))

    divide : {a : L} (s t : Square a a a a) → Σ[ u ∈ O ] add u s ≡ t
    divide {a} s t = u , p
      where
      fibre : I → I → Type₀
      fibre i j = fiber (_∙ s i j) (t i j)
      choice : (i j : I) → isContr (fibre i j)
      choice i j = isEquiv.equiv-proof (compPathr-isEquiv (s i j)) (t i j)
      c : (i j : I) → fibre i j
      c i j = hcomp (λ k → λ
        { (i = i0) → snd (choice i0 j) (refl , sym (lUnit (a j))) k
        ; (i = i1) → snd (choice i1 j) (refl , sym (lUnit (a j))) k
        ; (j = i0) → snd (choice i i0) (refl , sym (lUnit (a i))) k
        ; (j = i1) → snd (choice i i1) (refl , sym (lUnit (a i))) k })
        (fst (choice i j))
      u : O
      u i j = fst (c i j)
      p : add u s ≡ t
      p k i j = hcomp (λ r → λ
        { (i = i0) → lUnit (a j) (~ k ∧ ~ r)
        ; (i = i1) → lUnit (a j) (~ k ∧ ~ r)
        ; (j = i0) → lUnit (a i) (~ k ∧ ~ r)
        ; (j = i1) → lUnit (a i) (~ k ∧ ~ r)
        ; (k = i1) → t i j }) (snd (c i j) k)

    unique : {a : L} {s : Square a a a a} (p : sym a ≡ a) →
      PathP (λ i → Square (p i) (p i) a a) (turn s) s →
      PathP (λ i → Square (sym (p (~ i))) (p i) a a) (turn s) s →
      p ≡ λ i → sym (p (~ i))
    unique {a} {s} p v w k i j = hcomp (λ r → λ
      { (k = i0) → v i (~ r) j
      ; (k = i1) → w i (~ r) j
      ; (i = i0) → turn s (~ r) j
      ; (i = i1) → s (~ r) j
      ; (j = i0) → a (~ r)
      ; (j = i1) → a (~ r) }) (p i j)

    transported : {a : L} (p : sym a ≡ a) (s : Square a a a a) →
      PathP (λ i → Square (sym (p (~ i))) (p i) a a) (turn s) s
    transported {a} p s = subst (λ u →
      PathP (λ i → Square (sym (p (~ i))) (p i) a a) (turn u) u)
      (snd m) (sym (shift (fst m) (D a a)) ◁ λ i → add (fst m) (twisted a p i))
      where
      m = divide (D a a) s

  compare : {a : L} (s : Square a a a a) (p : sym a ≡ a) →
    PathP (λ i → Square (p i) (p i) a a) (turn s) s →
    p ≡ λ i → sym (p (~ i))
  compare s p v = unique p v (transported p s)

module At (X : Pointed₀) where
  private
    Z = typ (Ω (Ω X))
    e = pt (Ω (Ω X))
    L = e ≡ e

    torus : (a b : L) → Square b b a a
    torus a b i j = hcomp (λ k → λ
      { (i = i0) → lUnit (b j) (~ k)
      ; (i = i1) → lUnit (b j) (~ k)
      ; (j = i0) → rUnit (a i) (~ k)
      ; (j = i1) → rUnit (a i) (~ k) })
      (a i ∙ b j)

    swap : (a : L) → torus a a ≡ flipSquare (torus a a)
    swap a k i j = hcomp (λ r → λ
      { (i = i0) → adjust {b = a j} r k
      ; (i = i1) → adjust {b = a j} r k
      ; (j = i0) → adjust' {b = a i} r k
      ; (j = i1) → adjust' {b = a i} r k })
      (front k i j)
      where
      front : I → I → I → Z
      front k i j = hcomp (λ r → λ
        { (k = i0) → a i ∙ a j
        ; (k = i1) → a j ∙ a i
        ; (i = i0) → EH-refl-β {A = X} 0 (a j) r k
        ; (i = i1) → EH-refl-β {A = X} 0 (a j) r k
        ; (j = i0) → EH-α-refl {A = X} 0 (a i) r k
        ; (j = i1) → EH-α-refl {A = X} 0 (a i) r k })
        (EH {A = X} 0 (a i) (a j) k)
      adjust : {b : Z} → I → I → Z
      adjust {b} r k = hcomp (λ t → λ
        { (r = i0) → compPath-filler (sym (lUnit b)) (rUnit b) t k
        ; (r = i1) → b
        ; (k = i0) → lUnit b (~ r)
        ; (k = i1) → rUnit b (~ r ∧ t) })
        (lUnit b (~ r ∧ ~ k))
      adjust' : {b : Z} → I → I → Z
      adjust' {b} r k = hcomp (λ t → λ
        { (r = i0) → compPath-filler (sym (rUnit b)) (lUnit b) t k
        ; (r = i1) → b
        ; (k = i0) → rUnit b (~ r)
        ; (k = i1) → lUnit b (~ r ∧ t) })
        (rUnit b (~ r ∧ ~ k))

  reverse : {a : L} (p : sym a ≡ a) → p ≡ λ i → sym (p (~ i))
  reverse {a} p = compare (Ω X) (torus a a) p
    (cong turn (swap a) ◁ (λ i → torus a (p i)))

  cancel : {a : L} (p : sym a ≡ a) → cong sym p ∙ p ≡ refl
  cancel p = cong (_∙ p) (cong (cong sym) (reverse p)) ∙ lCancel p
