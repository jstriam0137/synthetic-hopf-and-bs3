{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DirectExteriorMarks where

-- Fuse the actual edge decomposition with all four longitude markings,
-- then cancel the two retained exterior strips around the same square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as D
import SyntheticGeometry.BS3.Selected.ExteriorCancellation as K
open K using (Box; change; paste)

private variable ℓ : Level

fuse : {X : Type ℓ} {w x y z : X}
  {p p₀ p₁ p₂ : w ≡ x} {q q₀ q₁ q₂ : y ≡ z} {r r′ : w ≡ y} {s s′ : x ≡ z}
  (a : p ≡ p₀) (b : q ≡ q₀) (c : p₀ ≡ p₁) (d : q₀ ≡ q₁)
  (e : r ≡ r′) (f : s ≡ s′) (g : p₁ ≡ p₂) (h : q₁ ≡ q₂)
  (v : Box p q r s)
  → change ((a ∙ c) ∙ g) ((b ∙ d) ∙ h) e f v
    ≡ change g h refl refl (change c d e f (change a b refl refl v))
fuse a b c d e f g h v = sym
  (cong (change g h refl refl) (K.compose-change a b refl refl c d e f v)
    ∙ K.compose-change (a ∙ c) (b ∙ d) (refl ∙ e) (refl ∙ f) g h refl refl v
    ∙ (λ i → change ((a ∙ c) ∙ g) ((b ∙ d) ∙ h)
      ((sym (rUnit (refl ∙ e)) ∙ sym (lUnit e)) i)
      ((sym (rUnit (refl ∙ f)) ∙ sym (lUnit f)) i) v))

module Full {C : Type ℓ} (t b l r : C)
  {p : Path (S.Susp C) S.north S.south} {q : Path (S.Susp C) S.south S.north}
  {p₀ : Path (S.Susp C) S.north S.north} {q₀ : Path (S.Susp C) S.south S.south}
  {p₁ : Path (S.Susp C) S.north S.south} {q₁ : Path (S.Susp C) S.south S.north}
  {p₂ : Path (S.Susp C) S.south S.south} {q₂ : Path (S.Susp C) S.north S.north}
  {x : Path (S.Susp C) S.north S.south} {y : Path (S.Susp C) S.south S.north}
  (dp : p ≡ p₀ ∙ (p₁ ∙ p₂)) (dq : q ≡ q₀ ∙ (q₁ ∙ q₂))
  (e₀ : p₀ ≡ refl) (f₀ : q₀ ≡ refl)
  (e₁ : p₁ ≡ S.merid t) (f₁ : q₁ ≡ sym (S.merid b))
  (e₂ : p₂ ≡ refl) (f₂ : q₂ ≡ refl)
  (xl : x ≡ S.merid l) (yr : y ≡ sym (S.merid r)) where

  top : p ≡ S.merid t
  top = (dp ∙ cong₂ _∙_ e₀ (cong₂ _∙_ e₁ e₂)) ∙ K.trim (S.merid t)
  bottom : q ≡ sym (S.merid b)
  bottom = (dq ∙ cong₂ _∙_ f₀ (cong₂ _∙_ f₁ f₂)) ∙ K.trim (sym (S.merid b))

  full : (v : Box p q x y)
    → change top bottom xl yr v
      ≡ K.full-square t b l r e₀ f₀ e₁ f₁ e₂ f₂ xl yr (change dp dq refl refl v)
  full v = fuse dp dq (cong₂ _∙_ e₀ (cong₂ _∙_ e₁ e₂))
    (cong₂ _∙_ f₀ (cong₂ _∙_ f₁ f₂)) xl yr
    (K.trim (S.merid t)) (K.trim (sym (S.merid b))) v

module Compare {C : Type ℓ} (t b l l′ r r′ : C) (u : l ≡ l′) (v : r ≡ r′)
  {p : Path (S.Susp C) S.north S.south} {q : Path (S.Susp C) S.south S.north}
  {p₀ : Path (S.Susp C) S.north S.north} {q₀ : Path (S.Susp C) S.south S.south}
  {p₁ : Path (S.Susp C) S.north S.south} {q₁ : Path (S.Susp C) S.south S.north}
  {p₂ : Path (S.Susp C) S.south S.south} {q₂ : Path (S.Susp C) S.north S.north}
  {x x′ : Path (S.Susp C) S.north S.south} {y y′ : Path (S.Susp C) S.south S.north}
  (dp : p ≡ p₀ ∙ (p₁ ∙ p₂)) (dq : q ≡ q₀ ∙ (q₁ ∙ q₂))
  (e₀ : p₀ ≡ refl) (f₀ : q₀ ≡ refl)
  (e₁ : p₁ ≡ S.merid t) (f₁ : q₁ ≡ sym (S.merid b))
  (e₂ : p₂ ≡ refl) (f₂ : q₂ ≡ refl)
  (xl : x ≡ S.merid l) (xm : x′ ≡ S.merid l′)
  (ym : y ≡ sym (S.merid r)) (yr : y′ ≡ sym (S.merid r′))
  (pre : Box p₀ q₀ x x′) (middle : Box p₁ q₁ x′ y) (post : Box p₂ q₂ y y′)
  (before : change e₀ f₀ xl xm pre ≡ K.Paste.before t b l r u)
  (after : change e₂ f₂ ym yr post ≡ K.Paste.after t b l r v) where

  module Whole = Full t b l r′ dp dq e₀ f₀ e₁ f₁ e₂ f₂ xl yr
  module Cancel = K.ThreePieces t b l l′ r r′ u v e₀ f₀ e₁ f₁ e₂ f₂ xl xm ym yr
    pre middle post before after

  finish : (z : Box p q x y′)
    → change dp dq refl refl z ≡ paste pre (paste middle post)
    → (target : D.Framed C)
    → Path (D.Framed C) (((t , b) , (l′ , r)) , change e₁ f₁ xm ym middle) target
    → Path (D.Framed C) (((t , b) , (l , r′)) , change Whole.top Whole.bottom xl yr z) target
  finish z pasting target central =
    cong (λ sq → ((t , b) , (l , r′)) , sq) (Whole.full z)
    ∙ Cancel.cancel (change dp dq refl refl z) pasting ∙ central
