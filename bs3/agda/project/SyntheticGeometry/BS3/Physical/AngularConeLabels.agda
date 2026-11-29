{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.AngularConeLabels where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (isPropUnit*)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Physical.OuterCone as O
import SyntheticGeometry.BS3.Physical.ThreeRayCones as T
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels; Adjacent)
import SyntheticGeometry.BS3.Physical.EquatorialMeridianData as E
import SyntheticGeometry.BS3.Physical.ConeRelabel as R

private
  variable ℓ : Level

module Axial {N A D U : Type ℓ} (set-N : isSet N) (set-A : isSet A) (set-D : isSet D)
  (g : U → D) where
  module C = T.Coordinates {N = N} {A = A} {D = D}
  view : U → Jn.join A D
  view u = Jn.inr (g u)
  module F = E.Rim {N = N} view
  code : N ⊎ U → Labels N A D
  code (inl n) = inl n
  code (inr u) = inr (inr (g u))
  label : (y : N ⊎ U) {x : Labels N A D} → x ≡ code y → C.tag x ≡ F.tag y
  label (inl n) p = cong C.tag p
  label (inr u) p = cong C.tag p

  wire-base : (y y′ : N ⊎ U) (e : Adjacent (code y) (code y′)) (j : O.Coordinates.Wire y y′)
    → R.rewire (label y refl) (label y′ refl) (C.wire (code y) (code y′) e)
      ≡ F.line y y′ j
  wire-base (inl n) (inl m) e j = transportRefl e ∙ set-N n m e j
  wire-base (inl n) (inr u) e j = isPropUnit* _ _
  wire-base (inr u) (inl n) e j = isPropUnit* _ _
  wire-base (inr u) (inr v) e j = transportRefl (cong Jn.inr e)
    ∙ cong (cong Jn.inr) (set-D (g u) (g v) e (cong g j))
  wire : (y y′ : N ⊎ U) {x x′ : Labels N A D}
    (p : x ≡ code y) (r : x′ ≡ code y′) (e : Adjacent x x′) (j : O.Coordinates.Wire y y′)
    → R.rewire (label y p) (label y′ r) (C.wire x x′ e) ≡ F.line y y′ j
  wire y y′ {x} {x′} p r e j = J
    (λ x p → (x′ : Labels N A D) (r : x′ ≡ code y′) (e : Adjacent x x′)
      → R.rewire (label y (sym p)) (label y′ r) (C.wire x x′ e) ≡ F.line y y′ j)
    (λ x′ r e → J
      (λ x′ r → (e : Adjacent (code y) x′)
        → R.rewire (label y refl) (label y′ (sym r)) (C.wire (code y) x′ e) ≡ F.line y y′ j)
      (λ e → wire-base y y′ e j) (sym r) e)
    (sym p) x′ r e
  weight-base : (a : A) (y : N ⊎ U) (h : C.Allowed (inl a) (code y))
    → R.move (Jn.inl a) (label y refl) (C.weight (inl a) (code y) h)
      ≡ F.Center.weights (Jn.inl a) (λ u → sym (Jn.push a (g u))) y
  weight-base a (inl n) h = isPropUnit* _ _
  weight-base a (inr u) h = transportRefl (sym (Jn.push a (g u)))
  weight : (a : A) (y : N ⊎ U) {x : Labels N A D} (p : x ≡ code y)
    (h : C.Allowed (inl a) x)
    → R.move (Jn.inl a) (label y p) (C.weight (inl a) x h)
      ≡ F.Center.weights (Jn.inl a) (λ u → sym (Jn.push a (g u))) y
  weight a y {x} p h = J
    (λ x p → (h : C.Allowed (inl a) x)
      → R.move (Jn.inl a) (label y (sym p)) (C.weight (inl a) x h)
        ≡ F.Center.weights (Jn.inl a) (λ u → sym (Jn.push a (g u))) y)
    (weight-base a y) (sym p) h

module Diagonal {N A D : Type ℓ} (set-N : isSet N) (set-A : isSet A) (set-D : isSet D) where
  module C = T.Coordinates {N = N} {A = A} {D = D}
  module F = E.Rim {N = N} {U = A} {Q = Jn.join A D} Jn.inl
  code : N ⊎ A → Labels N A D
  code (inl n) = inl n
  code (inr a) = inr (inl a)
  label : (y : N ⊎ A) {x : Labels N A D} → x ≡ code y → C.tag x ≡ F.tag y
  label (inl n) p = cong C.tag p
  label (inr a) p = cong C.tag p
  wire-base : (y y′ : N ⊎ A) (e : Adjacent (code y) (code y′)) (j : O.Coordinates.Wire y y′)
    → R.rewire (label y refl) (label y′ refl) (C.wire (code y) (code y′) e)
      ≡ F.line y y′ j
  wire-base (inl n) (inl m) e j = transportRefl e ∙ set-N n m e j
  wire-base (inl n) (inr a) e j = isPropUnit* _ _
  wire-base (inr a) (inl n) e j = isPropUnit* _ _
  wire-base (inr a) (inr b) e j = transportRefl (cong Jn.inl e)
    ∙ cong (cong Jn.inl) (set-A a b e j)
  wire : (y y′ : N ⊎ A) {x x′ : Labels N A D}
    (p : x ≡ code y) (r : x′ ≡ code y′) (e : Adjacent x x′) (j : O.Coordinates.Wire y y′)
    → R.rewire (label y p) (label y′ r) (C.wire x x′ e) ≡ F.line y y′ j
  wire y y′ {x} {x′} p r e j = J
    (λ x p → (x′ : Labels N A D) (r : x′ ≡ code y′) (e : Adjacent x x′)
      → R.rewire (label y (sym p)) (label y′ r) (C.wire x x′ e) ≡ F.line y y′ j)
    (λ x′ r e → J
      (λ x′ r → (e : Adjacent (code y) x′)
        → R.rewire (label y refl) (label y′ (sym r)) (C.wire (code y) x′ e) ≡ F.line y y′ j)
      (λ e → wire-base y y′ e j) (sym r) e)
    (sym p) x′ r e
  weight-base : (d : D) (y : N ⊎ A) (h : C.Allowed (inr d) (code y))
    → R.move (Jn.inr d) (label y refl) (C.weight (inr d) (code y) h)
      ≡ F.Center.weights (Jn.inr d) (λ a → Jn.push a d) y
  weight-base d (inl n) h = isPropUnit* _ _
  weight-base d (inr a) h = transportRefl (Jn.push a d)
  weight : (d : D) (y : N ⊎ A) {x : Labels N A D} (p : x ≡ code y)
    (h : C.Allowed (inr d) x)
    → R.move (Jn.inr d) (label y p) (C.weight (inr d) x h)
      ≡ F.Center.weights (Jn.inr d) (λ a → Jn.push a d) y
  weight d y {x} p h = J
    (λ x p → (h : C.Allowed (inr d) x)
      → R.move (Jn.inr d) (label y (sym p)) (C.weight (inr d) x h)
        ≡ F.Center.weights (Jn.inr d) (λ a → Jn.push a d) y)
    (weight-base d y) (sym p) h

