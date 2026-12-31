{-# OPTIONS --safe --cubical --guardedness #-}
module SmashCell where

-- A pair of cubes, based on the unions of faces φ and ψ, gives a
-- cube of the smash product based on φ ∨ ψ. We also need the path
-- to the unadjusted pair, with specified values along the axes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; ⋀comm→; ⋀comm→²)
open import Cubical.Data.Unit using (tt)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import CubicalCellSphere using (Cell; apply; module At)

∂ : I → I
∂ i = i ∨ ~ i

module Axes (X : Pointed₀) where
  private
    A = typ X
    o = pt X
    P = X ⋀ X

  left-edge : (y : A) → Path P (inr (o , y)) (inl tt)
  left-edge y i = push (inr y) (~ i)

  right-edge : (x : A) → Path P (inr (x , o)) (inl tt)
  right-edge x i = push (inl x) (~ i)

  axis : left-edge o ≡ right-edge o
  axis k i = push (push tt (~ k)) (~ i)

  -- At k = 0 the two paths agree on the intersection by reduction.
  -- At k = 1 we recover the original contraction of the right axis.
  edge : (φ : I) (x : A [ φ ↦ (λ _ → o) ]) (k : I) →
    Path P (inr (outS x , o)) (inl tt)
  edge φ x k i = hcomp (λ t → λ
    { (φ = i1) → axis (k ∨ ~ t) i
    ; (i = i0) → inr (outS x , o)
    ; (i = i1) → inl tt
    ; (k = i1) → right-edge (outS x) i })
    (right-edge (outS x) i)

  product : (φ ψ : I) (x : A [ φ ↦ (λ _ → o) ]) (y : A [ ψ ↦ (λ _ → o) ]) → I → P
  product φ ψ x y = hfill (λ i → λ
    { (φ = i1) → left-edge (outS y) i
    ; (ψ = i1) → edge φ x i0 i })
    (inS (inr (outS x , outS y)))

  adjust : {x y : P} {l r : x ≡ y} → l ≡ r → Square refl l (sym r) refl
  adjust {x} {y} {l} h i j = hcomp (λ k → λ
    { (i = i0) → y ; (i = i1) → l j
    ; (j = i0) → h k (~ i) ; (j = i1) → y })
    (l (~ i ∨ j))

-- Correct a path along ψ, leaving its endpoints and its φ-faces
-- fixed. The correction contracts the exceptional track to z.
straighten : {B : Type₀} (z : B) (φ ψ : I)
  (x y : B [ φ ∨ ψ ↦ (λ _ → z) ])
  (track : (k i : I) → B [ φ ∨ k ∨ ∂ i ↦ (λ _ → z) ])
  (p : (i : I) → B [ φ ∨ ψ ∨ ∂ i ↦ (λ
    { (φ = i1) → z ; (ψ = i1) → outS (track i0 i)
    ; (i = i0) → outS x ; (i = i1) → outS y }) ]) →
  I → B
straighten z φ ψ x y track p i = hcomp (λ k → λ
  { (φ = i1) → z
  ; (ψ = i1) → outS (track k i)
  ; (i = i0) → outS x
  ; (i = i1) → outS y })
  (outS (p i))

-- Concrete cells in the three dimensions used below. Their boundaries
-- and the interchange of the two coordinate blocks compute strictly.

module Ten where
  data A : Type₀ where
    o : A
    a : Cell 9 o

  data B : Type₀ where
    z : B
    b : Cell 19 z

  private
    pattern top = a _ _ _ _ _ _ _ _ _ _
    pattern doubleTop = b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

  pair : A → A → B
  pair o _ = z
  pair _ o = z
  pair (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)
       (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀) =
    b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀

  swap : B → B
  swap z = z
  swap (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀) =
    b s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀

  twice : (x : B) → swap (swap x) ≡ x
  twice z = refl
  twice doubleTop = refl

  cross : (x y : A) → swap (pair x y) ≡ pair y x
  cross o o = refl
  cross o top = refl
  cross top o = refl
  cross top top = refl

  coherent : (x y : A) → Square (cong swap (cross x y)) refl (twice (pair x y)) (cross y x)
  coherent o o = refl
  coherent o top = refl
  coherent top o = refl
  coherent top top = refl

  writeA : {X : Type₀} (x : X) → Cell 9 x → A → X
  writeA x c o = x
  writeA x c (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀) = c r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀

  etaA : (f : A → A) → writeA (f o) (apply 9 f a) ≡ f
  etaA f = funExt λ { o → refl ; top → refl }

  module SphereA = At 9 A o a writeA (λ _ _ → refl) (λ _ _ → refl) etaA

  writeB : {X : Type₀} (x : X) → Cell 19 x → B → X
  writeB x c z = x
  writeB x c (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀) =
    c r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀

  etaB : (f : B → B) → writeB (f z) (apply 19 f b) ≡ f
  etaB f = funExt λ { z → refl ; doubleTop → refl }

  module SphereB = At 19 B z b writeB (λ _ _ → refl) (λ _ _ → refl) etaB

  A∙ : Pointed₀
  A∙ = A , o
  B∙ : Pointed₀
  B∙ = B , z
  P = A∙ ⋀ A∙

  right : (x : A) → pair x o ≡ z
  right o = refl
  right top = refl

  collapse : P → B
  collapse (inl tt) = z
  collapse (inr (x , y)) = pair x y
  collapse (push (inl x) i) = right x (~ i)
  collapse (push (inr y) i) = z
  collapse (push (push tt j) i) = z

  intertwine : (x : P) → swap (collapse x) ≡ collapse (⋀comm→ {A = A∙} {B = A∙} x)
  intertwine (inl tt) = refl
  intertwine (inr (x , y)) = cross x y
  intertwine (push (inl o) i) = refl
  intertwine (push (inl top) i) = refl
  intertwine (push (inr o) i) = refl
  intertwine (push (inr top) i) = refl
  intertwine (push (push tt j) i) = refl

  coherence : (x : P) → Square (cong swap (intertwine x))
    (cong collapse (sym (⋀comm→² {A = A∙} {B = A∙} x))) (twice (collapse x))
    (intertwine (⋀comm→ {A = A∙} {B = A∙} x))
  coherence (inl tt) = refl
  coherence (inr (x , y)) = coherent x y
  coherence (push (inl o) i) = refl
  coherence (push (inl top) i) = refl
  coherence (push (inr o) i) = refl
  coherence (push (inr top) i) = refl
  coherence (push (push tt j) i) = refl

  private
    open Axes A∙

    boundary : I → I → I → I → I → I → I → I → I → I → I
    boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ =
      ∂ r₁ ∨ ∂ r₂ ∨ ∂ r₃ ∨ ∂ r₄ ∨ ∂ r₅ ∨ ∂ r₆ ∨ ∂ r₇ ∨ ∂ r₈ ∨ ∂ r₉ ∨ ∂ r₁₀

    expand : B → P
    expand z = inl tt
    expand (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀) =
      product (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)) (inS (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀)) i1

    spread : (x y : A) → inr (x , y) ≡ expand (pair x y)
    spread o y = left-edge y
    spread (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀) o =
      edge (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀) (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)) i0
    spread (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀) (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀) k =
      product (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)) (inS (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀)) k

    retract : (x : B) → x ≡ collapse (expand x)
    retract z = refl
    retract (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀) i =
      straighten z (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀)
        (inS (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀))
        (inS (collapse (expand (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀))))
        (λ k j → inS (collapse (edge (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)
          (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)) k j)))
        (λ j → inS (collapse (spread
          (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)
          (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀) j))) i

    section : (x : P) → x ≡ expand (collapse x)
    section (inl tt) = refl
    section (inr (x , y)) = spread x y
    section (push (inl o) i) j = adjust axis i j
    section (push (inl (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)) i) j =
      adjust (λ k → edge (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀)) k) i j
    section (push (inr y) i) j = adjust {l = left-edge y} refl i j
    section (push (push tt k) i) j = adjust (λ u → axis (u ∧ ~ k)) i j

  comparison : Iso P B
  comparison = iso collapse expand (λ x → sym (retract x)) (λ x → sym (section x))

module Seventeen where
  data A : Type₀ where
    o : A
    a : Cell 16 o

  data B : Type₀ where
    z : B
    b : Cell 33 z

  private
    pattern top = a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    pattern doubleTop = b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

  pair : A → A → B
  pair o _ = z
  pair _ o = z
  pair (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
       (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇) =
    b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
      s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇

  swap : B → B
  swap z = z
  swap (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
          s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇) =
    b s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇
      r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇

  twice : (x : B) → swap (swap x) ≡ x
  twice z = refl
  twice doubleTop = refl

  cross : (x y : A) → swap (pair x y) ≡ pair y x
  cross o o = refl
  cross o top = refl
  cross top o = refl
  cross top top = refl

  coherent : (x y : A) → Square (cong swap (cross x y)) refl (twice (pair x y)) (cross y x)
  coherent o o = refl
  coherent o top = refl
  coherent top o = refl
  coherent top top = refl

  writeA : {X : Type₀} (x : X) → Cell 16 x → A → X
  writeA x c o = x
  writeA x c (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇) =
    c r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇

  etaA : (f : A → A) → writeA (f o) (apply 16 f a) ≡ f
  etaA f = funExt λ { o → refl ; top → refl }

  module SphereA = At 16 A o a writeA (λ _ _ → refl) (λ _ _ → refl) etaA

  writeB : {X : Type₀} (x : X) → Cell 33 x → B → X
  writeB x c z = x
  writeB x c (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
                s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇) =
    c r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
      s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇

  etaB : (f : B → B) → writeB (f z) (apply 33 f b) ≡ f
  etaB f = funExt λ { z → refl ; doubleTop → refl }

  module SphereB = At 33 B z b writeB (λ _ _ → refl) (λ _ _ → refl) etaB

  A∙ : Pointed₀
  A∙ = A , o
  B∙ : Pointed₀
  B∙ = B , z
  P = A∙ ⋀ A∙

  right : (x : A) → pair x o ≡ z
  right o = refl
  right top = refl

  collapse : P → B
  collapse (inl tt) = z
  collapse (inr (x , y)) = pair x y
  collapse (push (inl x) i) = right x (~ i)
  collapse (push (inr y) i) = z
  collapse (push (push tt j) i) = z

  intertwine : (x : P) → swap (collapse x) ≡ collapse (⋀comm→ {A = A∙} {B = A∙} x)
  intertwine (inl tt) = refl
  intertwine (inr (x , y)) = cross x y
  intertwine (push (inl o) i) = refl
  intertwine (push (inl top) i) = refl
  intertwine (push (inr o) i) = refl
  intertwine (push (inr top) i) = refl
  intertwine (push (push tt j) i) = refl

  coherence : (x : P) → Square (cong swap (intertwine x))
    (cong collapse (sym (⋀comm→² {A = A∙} {B = A∙} x))) (twice (collapse x))
    (intertwine (⋀comm→ {A = A∙} {B = A∙} x))
  coherence (inl tt) = refl
  coherence (inr (x , y)) = coherent x y
  coherence (push (inl o) i) = refl
  coherence (push (inl top) i) = refl
  coherence (push (inr o) i) = refl
  coherence (push (inr top) i) = refl
  coherence (push (push tt j) i) = refl

  private
    open Axes A∙

    boundary : I → I → I → I → I → I → I → I → I → I → I → I → I → I → I → I → I → I
    boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ =
      ∂ r₁ ∨ ∂ r₂ ∨ ∂ r₃ ∨ ∂ r₄ ∨ ∂ r₅ ∨ ∂ r₆ ∨ ∂ r₇ ∨ ∂ r₈ ∨ ∂ r₉
      ∨ ∂ r₁₀ ∨ ∂ r₁₁ ∨ ∂ r₁₂ ∨ ∂ r₁₃ ∨ ∂ r₁₄ ∨ ∂ r₁₅ ∨ ∂ r₁₆ ∨ ∂ r₁₇

    expand : B → P
    expand z = inl tt
    expand (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
              s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇) =
      product (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇))
        (inS (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇)) i1

    spread : (x y : A) → inr (x , y) ≡ expand (pair x y)
    spread o y = left-edge y
    spread (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇) o =
      edge (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)) i0
    spread (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
           (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇) k =
      product (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇))
        (inS (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇)) k

    retract : (x : B) → x ≡ collapse (expand x)
    retract z = refl
    retract (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
               s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇) i =
      straighten z (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇)
        (inS (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
                s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇))
        (inS (collapse (expand (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇
                                  s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇))))
        (λ k j → inS (collapse (edge
          (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
          (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)) k j)))
        (λ j → inS (collapse (spread
          (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
          (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇) j))) i

    section : (x : P) → x ≡ expand (collapse x)
    section (inl tt) = refl
    section (inr (x , y)) = spread x y
    section (push (inl o) i) j = adjust axis i j
    section (push (inl (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)) i) j =
      adjust (λ k → edge (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇)) k) i j
    section (push (inr y) i) j = adjust {l = left-edge y} refl i j
    section (push (push tt k) i) j = adjust (λ u → axis (u ∧ ~ k)) i j

  comparison : Iso P B
  comparison = iso collapse expand (λ x → sym (retract x)) (λ x → sym (section x))

module Eighteen where
  data A : Type₀ where
    o : A
    a : Cell 17 o

  data B : Type₀ where
    z : B
    b : Cell 35 z

  private
    pattern top = a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    pattern doubleTop = b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

  pair : A → A → B
  pair o _ = z
  pair _ o = z
  pair (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
       (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈) =
    b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
      s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈

  swap : B → B
  swap z = z
  swap (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
          s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈) =
    b s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈
      r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈

  twice : (x : B) → swap (swap x) ≡ x
  twice z = refl
  twice doubleTop = refl

  cross : (x y : A) → swap (pair x y) ≡ pair y x
  cross o o = refl
  cross o top = refl
  cross top o = refl
  cross top top = refl

  coherent : (x y : A) → Square (cong swap (cross x y)) refl (twice (pair x y)) (cross y x)
  coherent o o = refl
  coherent o top = refl
  coherent top o = refl
  coherent top top = refl

  writeA : {X : Type₀} (x : X) → Cell 17 x → A → X
  writeA x c o = x
  writeA x c (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈) =
    c r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈

  etaA : (f : A → A) → writeA (f o) (apply 17 f a) ≡ f
  etaA f = funExt λ { o → refl ; top → refl }

  module SphereA = At 17 A o a writeA (λ _ _ → refl) (λ _ _ → refl) etaA

  writeB : {X : Type₀} (x : X) → Cell 35 x → B → X
  writeB x c z = x
  writeB x c (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
                s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈) =
    c r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
      s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈

  etaB : (f : B → B) → writeB (f z) (apply 35 f b) ≡ f
  etaB f = funExt λ { z → refl ; doubleTop → refl }

  module SphereB = At 35 B z b writeB (λ _ _ → refl) (λ _ _ → refl) etaB

  A∙ : Pointed₀
  A∙ = A , o
  B∙ : Pointed₀
  B∙ = B , z
  P = A∙ ⋀ A∙

  right : (x : A) → pair x o ≡ z
  right o = refl
  right top = refl

  collapse : P → B
  collapse (inl tt) = z
  collapse (inr (x , y)) = pair x y
  collapse (push (inl x) i) = right x (~ i)
  collapse (push (inr y) i) = z
  collapse (push (push tt j) i) = z

  intertwine : (x : P) → swap (collapse x) ≡ collapse (⋀comm→ {A = A∙} {B = A∙} x)
  intertwine (inl tt) = refl
  intertwine (inr (x , y)) = cross x y
  intertwine (push (inl o) i) = refl
  intertwine (push (inl top) i) = refl
  intertwine (push (inr o) i) = refl
  intertwine (push (inr top) i) = refl
  intertwine (push (push tt j) i) = refl

  coherence : (x : P) → Square (cong swap (intertwine x))
    (cong collapse (sym (⋀comm→² {A = A∙} {B = A∙} x))) (twice (collapse x))
    (intertwine (⋀comm→ {A = A∙} {B = A∙} x))
  coherence (inl tt) = refl
  coherence (inr (x , y)) = coherent x y
  coherence (push (inl o) i) = refl
  coherence (push (inl top) i) = refl
  coherence (push (inr o) i) = refl
  coherence (push (inr top) i) = refl
  coherence (push (push tt j) i) = refl

  private
    open Axes A∙

    boundary : I → I → I → I → I → I → I → I → I → I → I → I → I → I → I → I → I → I → I
    boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈ =
      ∂ r₁ ∨ ∂ r₂ ∨ ∂ r₃ ∨ ∂ r₄ ∨ ∂ r₅ ∨ ∂ r₆ ∨ ∂ r₇ ∨ ∂ r₈ ∨ ∂ r₉
      ∨ ∂ r₁₀ ∨ ∂ r₁₁ ∨ ∂ r₁₂ ∨ ∂ r₁₃ ∨ ∂ r₁₄ ∨ ∂ r₁₅ ∨ ∂ r₁₆ ∨ ∂ r₁₇ ∨ ∂ r₁₈

    expand : B → P
    expand z = inl tt
    expand (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
              s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈) =
      product (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈))
        (inS (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈)) i1

    spread : (x y : A) → inr (x , y) ≡ expand (pair x y)
    spread o y = left-edge y
    spread (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈) o =
      edge (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)) i0
    spread (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
           (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈) k =
      product (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈))
        (inS (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈)) k

    retract : (x : B) → x ≡ collapse (expand x)
    retract z = refl
    retract (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
               s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈) i =
      straighten z (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
        (boundary s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈)
        (inS (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
                s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈))
        (inS (collapse (expand (b r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈
                                  s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈))))
        (λ k j → inS (collapse (edge
          (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
          (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)) k j)))
        (λ j → inS (collapse (spread
          (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
          (a s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ s₁₈) j))) i

    section : (x : P) → x ≡ expand (collapse x)
    section (inl tt) = refl
    section (inr (x , y)) = spread x y
    section (push (inl o) i) j = adjust axis i j
    section (push (inl (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)) i) j =
      adjust (λ k → edge (boundary r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)
        (inS (a r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈)) k) i j
    section (push (inr y) i) j = adjust {l = left-edge y} refl i j
    section (push (push tt k) i) j = adjust (λ u → axis (u ∧ ~ k)) i j

  comparison : Iso P B
  comparison = iso collapse expand (λ x → sym (retract x)) (λ x → sym (section x))
