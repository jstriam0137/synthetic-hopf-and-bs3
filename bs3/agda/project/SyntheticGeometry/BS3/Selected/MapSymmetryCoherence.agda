{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.MapSymmetryCoherence where

-- Naturality of the retained inverse-distribution filler for arbitrary
-- maps.  A cubical filler supplies the all-reflexive case; ordinary path
-- induction then gives the full statement.  No strict cone or truncation
-- of a fixed target path space is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel)
import SyntheticGeometry.BS3.Selected.SymmetryCoherence as Original

private variable ℓ ℓ′ : Level

private
  point-comp-fill : {X : Type ℓ} (x : X) → I → I → I → X
  point-comp-fill x r k j = hfill
    (λ _ → λ { (j = i0) → x ; (j = i1) → x ; (r = i0) → x })
    (inS x) k

  point-comp : {X : Type ℓ} (x : X) (r : I) → x ≡ x
  point-comp x r j = point-comp-fill x r i1 j

  point-inverse : {X : Type ℓ} (x : X) → I → I → I → X
  point-inverse x r i j = hcomp
    (λ _ → λ { (i = i0) → x ; (i = i1) → x
               ; (j = i0) → x ; (j = i1) → x ; (r = i0) → x }) x

  point-symmetry : {X : Type ℓ} (x : X) (r : I)
    → sym (point-comp x r) ≡ point-comp x r
  point-symmetry x r i j = hcomp
    (λ _ → λ { (j = i0) → x ; (j = i1) → x ; (r = i0) → x })
    (point-inverse x r j i)

  point-functor : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X) (r : I)
    → cong f (point-comp x r) ≡ point-comp (f x) r
  point-functor f x r i j = hcomp
    (λ k → λ { (j = i0) → f x ; (j = i1) → f x
               ; (i = i0) → f (point-comp-fill x r k j)
               ; (r = i0) → f x }) (f x)

  left : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X) (r : I)
    → cong f (sym (point-comp x r)) ≡ point-comp (f x) r
  left f x r i j = hcomp
    (λ k → λ { (i = i0) → f (point-comp x r (~ j))
               ; (i = i1) → point-functor f x r k j
               ; (j = i0) → f x ; (j = i1) → f x ; (r = i0) → f x })
    (f (point-symmetry x r i j))

  right : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X) (r : I)
    → cong f (sym (point-comp x r)) ≡ point-comp (f x) r
  right f x r i j = hcomp
    (λ k → λ { (i = i0) → f (point-comp x r (~ j))
               ; (i = i1) → point-symmetry (f x) r k j
               ; (j = i0) → f x ; (j = i1) → f x ; (r = i0) → f x })
    (point-functor f x r i (~ j))

  at-unit : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X)
    → Original.Statement f (refl {x = x}) refl
  at-unit f x h i j = hcomp
    (λ r → λ { (h = i0) → left f x r i j
               ; (h = i1) → right f x r i j
               ; (i = i0) → f (point-comp x r (~ j))
               ; (i = i1) → point-comp (f x) r j
               ; (j = i0) → f x ; (j = i1) → f x }) (f x)

natural : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x y z : X} (p : x ≡ y) (q : y ≡ z) → Original.Statement f p q
natural {X = X} f {x = x} p q = J
  (λ y p → {z : X} (q : y ≡ z) → Original.Statement f p q)
  (λ q → J (λ z q → Original.Statement f refl q) (at-unit f x) q) p q

unit : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X)
  → Original.Statement f (refl {x = x}) refl
unit = at-unit

unit-beta : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X)
  → natural f (refl {x = x}) refl ≡ unit f x
unit-beta {X = X} f x =
  (λ h → JRefl
    (λ y p → {z : X} (q : y ≡ z) → Original.Statement f p q)
    (λ q → J (λ z q → Original.Statement f refl q) (at-unit f x) q) h refl)
  ∙ JRefl (λ z q → Original.Statement f refl q) (at-unit f x)

inverse-with-tail : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x y z : X} (p : x ≡ y) (q : y ≡ z)
  {r : f x ≡ f z}
  (u : cong f p ∙ cong f q ≡ r)
  (v : sym (cong f q) ∙ sym (cong f p) ≡ sym r)
  → symDistr (cong f p) (cong f q) ∙ v ≡ cong sym u
  → congFunct f (sym q) (sym p) ∙ v
    ≡ cong (cong f) (sym (symDistr p q))
      ∙ cong sym (congFunct f p q ∙ u)
inverse-with-tail f p q u v unit =
  sym (compPathl-cancel (sym s) (cneg ∙ v))
  ∙ cong (sym s ∙_) (assoc s cneg v)
  ∙ cong (λ h → sym s ∙ (h ∙ v)) (natural f p q)
  ∙ cong (sym s ∙_) (sym (assoc cpos d v))
  ∙ cong (λ h → sym s ∙ (cpos ∙ h)) unit
  ∙ cong (sym s ∙_) (sym (congFunct sym (congFunct f p q) u))
  where
  s = cong (cong f) (symDistr p q)
  cneg = congFunct f (sym q) (sym p)
  cpos = cong sym (congFunct f p q)
  d = symDistr (cong f p) (cong f q)
