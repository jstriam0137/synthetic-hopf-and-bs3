{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.ParametricEquatorialMark where

-- A dependent vertex reading supplies the complete square for the
-- exact retained parametric chart cocycle.  All transport fillers are
-- retained, including their equality at both marked endpoints.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Cellular.ParametricJoinChart as Chart

mapped-path : ∀ {ℓP ℓV ℓW} {Params : Type ℓP}
  (V : Params → Type ℓV) (W : Params → Type ℓW)
  (f : (p : Params) → V p → W p)
  {p q : Params} (r : p ≡ q) {x : V p} {y : V q}
  (px : PathP (λ i → V (r i)) x y)
  → substCommSlice V W f r x ∙ cong (f q) (fromPathP px)
    ≡ fromPathP (λ i → f (r i) (px i))
mapped-path V W f {p} {q} r {x} {y} px =
  sym (Square→compPath (λ j i → transport-fillerExt⁻ (cong W r) i (f (r i) (vertexFill i j))))
    ∙ sym (lUnit (fromPathP (λ i → f (r i) (px i))))
  where
  vertexFill : (i j : I) → V (r i)
  vertexFill i j = transp (λ k → V (r (i ∧ (j ∨ k)))) (j ∨ ~ i) (px (i ∧ j))

private
  uncompose-left : ∀ {ℓ} {A : Type ℓ} {x y z : A}
    (p : x ≡ y) (q : y ≡ z) (r : x ≡ z)
    → p ∙ q ≡ r → q ≡ sym p ∙ r
  uncompose-left p q r h = lUnit q
    ∙ cong (_∙ q) (sym (lCancel p)) ∙ sym (assoc (sym p) p q)
    ∙ cong (sym p ∙_) h

module Natural {ℓP ℓV ℓA ℓB : Level} {Params : Type ℓP}
  (V : Params → Type ℓV) (A : Params → Type ℓA) (B : Params → Type ℓB)
  (chart : (p : Params) → V p ≃ J.join (A p) (B p)) where
  module N = Chart.Natural V A B chart using (natural; natural-computes)
  W : Params → Type (ℓ-max ℓA ℓB)
  W p = J.join (A p) (B p)
  f : (p : Params) → V p → W p
  f p = chart p .fst

  marked : {p q : Params} (r : p ≡ q)
    {x : V p} {x′ : V q} {y : B p} {y′ : B q}
    (px : PathP (λ i → V (r i)) x x′)
    (py : PathP (λ i → B (r i)) y y′)
    (alpha : f p x ≡ J.inr y) (beta : f q x′ ≡ J.inr y′)
    (reading : PathP (λ i → f (r i) (px i) ≡ J.inr (py i)) alpha beta)
    → cong (f q) (fromPathP px) ∙ beta
      ≡ N.natural r x ∙
        (cong (J.join→ (subst A r) (subst B r)) alpha ∙ cong J.inr (fromPathP py))
  marked {p} {q} r {x} {x′} {y} {y′} px py alpha beta reading =
    cong (_∙ beta) (uncompose-left s (cong (f q) (fromPathP px)) cx (mapped-path V W f r px))
    ∙ sym (assoc (sym s) cx beta)
    ∙ cong (sym s ∙_) read-square
    ∙ cong (λ z → sym s ∙ (cong (subst W r) alpha ∙ z))
      (sym (mapped-path B W (λ _ → J.inr) r py))
    ∙ cong (sym s ∙_) (assoc (cong (subst W r) alpha) (t (J.inr y)) dy)
    ∙ cong (λ z → sym s ∙ (z ∙ dy)) natural-square
    ∙ cong (sym s ∙_) (sym (assoc (t (f p x)) (cong post alpha) dy))
    ∙ assoc (sym s) (t (f p x)) (cong post alpha ∙ dy)
    ∙ cong (_∙ (cong post alpha ∙ dy)) (sym (N.natural-computes r x))
    where
    post = J.join→ (subst A r) (subst B r)
    s = substCommSlice V W f r x
    t : (z : W p) → subst W r z ≡ post z
    t = Chart.join-transport (cong A r) (cong B r)
    cx : subst W r (f p x) ≡ f q x′
    cx = fromPathP (λ i → f (r i) (px i))
    cy : subst W r (J.inr y) ≡ J.inr y′
    cy = fromPathP (λ i → J.inr {A = A (r i)} (py i))
    dy : post (J.inr y) ≡ J.inr y′
    dy = cong J.inr (fromPathP py)
    read-square : cx ∙ beta ≡ cong (subst W r) alpha ∙ cy
    read-square = Square→compPath (λ i j → transport-fillerExt⁻ (cong W r) i (reading i j))
    natural-square : cong (subst W r) alpha ∙ t (J.inr y) ≡ t (f p x) ∙ cong post alpha
    natural-square = Square→compPath (λ i j → t (alpha i) j)


-- Changing the pole coordinate by a pointwise homotopy retains the
-- complete marked square.  Its equatorial component is literally fixed.
change-poles : ∀ {ℓA ℓB ℓC ℓD}
  {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} {D : Type ℓD}
  {f f′ : A → C} {g : B → D} (h : (a : A) → f a ≡ f′ a)
  {u : J.join A B} {y : B} {z : J.join C D} {y′ : D}
  (p : z ≡ J.join→ f g u) (alpha : u ≡ J.inr y) (d : g y ≡ y′)
  → p ∙ (cong (J.join→ f g) alpha ∙ cong J.inr d)
    ≡ (p ∙ Chart.join-homotopy {g = g} {g' = g} h (λ _ → refl) u)
      ∙ (cong (J.join→ f′ g) alpha ∙ cong J.inr d)
change-poles {f = f} {f′} {g} h {u} {y} p alpha d =
  cong (p ∙_) (cong (_∙ cong J.inr d)
    (rUnit (cong (J.join→ f g) alpha)
      ∙ Square→compPath (λ i j → Chart.join-homotopy {g = g} {g' = g} h (λ _ → refl) (alpha i) j))
    ∙ sym (assoc (Chart.join-homotopy {g = g} {g' = g} h (λ _ → refl) u)
      (cong (J.join→ f′ g) alpha) (cong J.inr d)))
  ∙ assoc p (Chart.join-homotopy {g = g} {g' = g} h (λ _ → refl) u)
    (cong (J.join→ f′ g) alpha ∙ cong J.inr d)
