{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ThreeRayCones where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.OuterCone as O
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments hiding (segment-image)

private
  variable ℓ : Level

module Coordinates {N A D : Type ℓ} where
  angle : A ⊎ D → Jn.join A D
  angle (inl a) = Jn.inl a
  angle (inr d) = Jn.inr d
  tag : Labels N A D → N ⊎ Jn.join A D
  tag (inl n) = inl n
  tag (inr p) = inr (angle p)
  node : (z : Labels N A D) → ray z ≡ O.Coordinates.ray (tag z)
  node (inl n) = refl
  node (inr (inl a)) = refl
  node (inr (inr d)) = refl
  wire : (x y : Labels N A D) → Adjacent x y → O.Coordinates.Wire (tag x) (tag y)
  wire (inl n) (inl m) e = e
  wire (inl n) (inr (inl a)) e = e
  wire (inl n) (inr (inr d)) e = e
  wire (inr (inl a)) (inl n) e = e
  wire (inr (inr d)) (inl n) e = e
  wire (inr (inl a)) (inr (inl b)) e = cong Jn.inl e
  wire (inr (inl a)) (inr (inr d)) e = Jn.push a d
  wire (inr (inr d)) (inr (inl a)) e = sym (Jn.push a d)
  wire (inr (inr d)) (inr (inr e)) p = cong Jn.inr p

  segment-image : (x y : Labels N A D) (e : Adjacent x y)
    → segment x y e ∙ node y ≡ node x ∙ O.Coordinates.segment (tag x) (tag y) (wire x y e)
  segment-image (inl n) (inl m) e = sym (rUnit _) ∙ lUnit _
  segment-image (inl n) (inr (inl a)) e = sym (rUnit _) ∙ lUnit _
  segment-image (inl n) (inr (inr d)) e = sym (rUnit _) ∙ lUnit _
  segment-image (inr (inl a)) (inl n) e = sym (rUnit _) ∙ lUnit _
  segment-image (inr (inr d)) (inl n) e = sym (rUnit _) ∙ lUnit _
  segment-image (inr (inl a)) (inr (inl b)) e = sym (rUnit _) ∙ lUnit _
  segment-image (inr (inl a)) (inr (inr d)) e = sym (rUnit _) ∙ lUnit _
  segment-image (inr (inr d)) (inr (inl a)) e = sym (rUnit _) ∙ lUnit _
  segment-image (inr (inr d)) (inr (inr e)) p = sym (rUnit _) ∙ lUnit _

  Allowed : A ⊎ D → Labels N A D → Type ℓ
  Allowed (inl a) (inr (inl b)) = b ≡ a
  Allowed (inr d) (inr (inr e)) = e ≡ d
  Allowed (inl a) (inl n) = Unit*
  Allowed (inr d) (inl n) = Unit*
  Allowed (inl a) (inr (inr d)) = Unit*
  Allowed (inr d) (inr (inl a)) = Unit*
  weight : (p : A ⊎ D) (x : Labels N A D)
    → Allowed p x → O.Coordinates.Chart (angle p) (tag x)
  weight (inl a) (inl n) u = u
  weight (inl a) (inr (inl b)) u = cong Jn.inl u
  weight (inl a) (inr (inr d)) u = sym (Jn.push a d)
  weight (inr d) (inl n) u = u
  weight (inr d) (inr (inl a)) u = Jn.push a d
  weight (inr d) (inr (inr e)) u = cong Jn.inr u

  lawful : isSet A → isSet D → (p : A ⊎ D) (x y : Labels N A D)
    (e : Adjacent x y) (u : Allowed p x) (v : Allowed p y)
    → O.Coordinates.Permits (angle p) (tag x) (tag y) (wire x y e) (weight p x u) (weight p y v)
  lawful sa sd p (inl n) y e u v = tt*
  lawful sa sd p (inr (inl a)) (inl n) e u v = tt*
  lawful sa sd p (inr (inr d)) (inl n) e u v = tt*
  lawful sa sd (inl a) (inr (inl x)) (inr (inl y)) e u v =
    sym (cong-∙ Jn.inl e v) ∙ cong (cong Jn.inl) (sa x a (e ∙ v) u)
  lawful sa sd (inl a) (inr (inl x)) (inr (inr d)) e u v =
    J (λ a p → Jn.push x d ∙ sym (Jn.push a d) ≡ cong Jn.inl p) (rCancel (Jn.push x d)) u
  lawful sa sd (inl a) (inr (inr d)) (inr (inl y)) e u v =
    J (λ a p → sym (Jn.push y d) ∙ cong Jn.inl p ≡ sym (Jn.push a d))
      (sym (rUnit (sym (Jn.push y d)))) v
  lawful sa sd (inl a) (inr (inr x)) (inr (inr y)) e u v =
    J (λ y p → cong Jn.inr p ∙ sym (Jn.push a y) ≡ sym (Jn.push a x))
      (sym (lUnit (sym (Jn.push a x)))) e
  lawful sa sd (inr d) (inr (inl x)) (inr (inl y)) e u v =
    J (λ y p → cong Jn.inl p ∙ Jn.push y d ≡ Jn.push x d)
      (sym (lUnit (Jn.push x d))) e
  lawful sa sd (inr d) (inr (inl a)) (inr (inr y)) e u v =
    J (λ d p → Jn.push a y ∙ cong Jn.inr p ≡ Jn.push a d)
      (sym (rUnit (Jn.push a y))) v
  lawful sa sd (inr d) (inr (inr x)) (inr (inl a)) e u v =
    J (λ d p → sym (Jn.push a x) ∙ Jn.push a d ≡ cong Jn.inr p)
      (lCancel (Jn.push a x)) u
  lawful sa sd (inr d) (inr (inr x)) (inr (inr y)) e u v =
    sym (cong-∙ Jn.inr e v) ∙ cong (cong Jn.inr) (sd x d (e ∙ v) u)

  follows : (a : A) (d : D) (x : Labels N A D) (ax : Allowed (inl a) x) (di : Allowed (inr d) x)
    → O.Coordinates.Follows (Jn.push a d) (tag x) (weight (inl a) x ax) (weight (inr d) x di)
  follows a d (inl n) ax di = tt*
  follows a d (inr (inl x)) ax di =
    J (λ a p → cong Jn.inl p ∙ Jn.push a d ≡ Jn.push x d)
      (sym (lUnit (Jn.push x d))) ax
  follows a d (inr (inr y)) ax di =
    J (λ d p → sym (Jn.push a y) ∙ Jn.push a d ≡ cong Jn.inr p)
      (lCancel (Jn.push a y)) di

  in-chamber : (n : N) (a : A) (d : D) (x : Labels N A D)
    → Bound n a d x → Allowed (inl a) x × Allowed (inr d) x
  in-chamber n a d (inl m) b = tt* , tt*
  in-chamber n a d (inr (inl b)) p = p , tt*
  in-chamber n a d (inr (inr e)) p = tt* , p

module Graph {N A D V E : Type ℓ} (sa : isSet A) (sd : isSet D)
  (l r : E → V) (colors : V → Labels N A D)
  (adj : (e : E) → Adjacent (colors (l e)) (colors (r e)))
  (f : G.Graph V E l r → Space N A D)
  (vertices : (v : V) → f (G.vertex v) ≡ O.Coordinates.ray (Coordinates.tag (colors v)))
  (darts : (e : E) → cong f (G.edge e) ∙ vertices (r e)
    ≡ vertices (l e) ∙ O.Coordinates.segment
      (Coordinates.tag (colors (l e))) (Coordinates.tag (colors (r e)))
      (Coordinates.wire (colors (l e)) (colors (r e)) (adj e))) where
  open Coordinates {N = N} {A = A} {D = D}
  module Cone = O.Graph l r (tag ∘ colors)
    (λ e → wire (colors (l e)) (colors (r e)) (adj e)) f vertices darts
    using (Cones; section; change)
  cone : (p : A ⊎ D) → ((v : V) → Allowed p (colors v)) → Cone.Cones
  cone p ok = angle p , (λ v → weight p (colors v) (ok v)) ,
    (λ e → lawful sa sd p (colors (l e)) (colors (r e)) (adj e) (ok (l e)) (ok (r e)))
  radial : (p : A ⊎ D) (ok : (v : V) → Allowed p (colors v))
    (z : G.Graph V E l r) → f z ≡ Jn.inr (angle p)
  radial p ok = Cone.section (cone p ok)
  shared : isGroupoid (Jn.join A D) → (a : A) (d : D)
    (ax : (v : V) → Allowed (inl a) (colors v))
    (di : (v : V) → Allowed (inr d) (colors v)) (z : G.Graph V E l r)
    → radial (inl a) ax z ∙ cong Jn.inr (Jn.push a d) ≡ radial (inr d) di z
  shared one a d ax di = Cone.change one (cone (inl a) ax) (cone (inr d) di)
    (Jn.push a d) (λ v → follows a d (colors v) (ax v) (di v))
