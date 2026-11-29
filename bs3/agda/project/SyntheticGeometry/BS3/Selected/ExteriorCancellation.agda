{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ExteriorCancellation where

-- Pasting and cancelling the two actual longitude changes surrounding
-- a complete transverse square.  All four edges and the whole square
-- remain in the original untruncated target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as D

private variable ℓ ℓ′ : Level

private
  data Edge : Type₀ where
    top-edge bottom-edge left-edge right-edge : Edge

Box : {X : Type ℓ} {a b c d : X}
  → a ≡ b → c ≡ d → a ≡ c → b ≡ d → Type ℓ
Box p q r s = Square r s p q

change : {X : Type ℓ} {a b c d : X}
  {p p′ : a ≡ b} {q q′ : c ≡ d} {r r′ : a ≡ c} {s s′ : b ≡ d}
  → p ≡ p′ → q ≡ q′ → r ≡ r′ → s ≡ s′
  → Box p q r s → Box p′ q′ r′ s′
change ep eq er es z = transport (λ i → Box (ep i) (eq i) (er i) (es i)) z

change-filler : {X : Type ℓ} {a b c d : X}
  {p p′ : a ≡ b} {q q′ : c ≡ d} {r r′ : a ≡ c} {s s′ : b ≡ d}
  (ep : p ≡ p′) (eq : q ≡ q′) (er : r ≡ r′) (es : s ≡ s′)
  (z : Box p q r s)
  → PathP (λ i → Box (ep i) (eq i) (er i) (es i)) z (change ep eq er es z)
change-filler ep eq er es z = transport-filler (λ i → Box (ep i) (eq i) (er i) (es i)) z

compose-change : {X : Type ℓ} {a b c d : X}
  {p p′ p″ : a ≡ b} {q q′ q″ : c ≡ d} {r r′ r″ : a ≡ c} {s s′ s″ : b ≡ d}
  (ep : p ≡ p′) (eq : q ≡ q′) (er : r ≡ r′) (es : s ≡ s′)
  (fp : p′ ≡ p″) (fq : q′ ≡ q″) (fr : r′ ≡ r″) (fs : s′ ≡ s″)
  (z : Box p q r s)
  → change fp fq fr fs (change ep eq er es z)
    ≡ change (ep ∙ fp) (eq ∙ fq) (er ∙ fr) (es ∙ fs) z
compose-change {a = a} {b} {c} {d} ep eq er es fp fq fr fs z = sym
  (substComposite shape (λ i → pack (ep i) (eq i) (er i) (es i))
    (λ i → pack (fp i) (fq i) (fr i) (fs i)) z)
  where
  edge-type : Edge → Type _
  edge-type top-edge = a ≡ b
  edge-type bottom-edge = c ≡ d
  edge-type left-edge = a ≡ c
  edge-type right-edge = b ≡ d
  pack : a ≡ b → c ≡ d → a ≡ c → b ≡ d → (e : Edge) → edge-type e
  pack p q r s top-edge = p
  pack p q r s bottom-edge = q
  pack p q r s left-edge = r
  pack p q r s right-edge = s
  shape : ((e : Edge) → edge-type e) → Type _
  shape e = Box (e top-edge) (e bottom-edge) (e left-edge) (e right-edge)

paste : {X : Type ℓ} {a b c d e f : X}
  {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
  {t : b ≡ e} {u : d ≡ f} {v : e ≡ f}
  → Box p q r s → Box t u s v → Box (p ∙ t) (q ∙ u) r v
paste one two = one ∙v two

cylinder : {A : Type ℓ} {X : Type ℓ′} {f g : A → X}
  (h : (z : A) → f z ≡ g z) {x y : A} (r : x ≡ y)
  → Box (h x) (h y) (cong f r) (cong g r)
cylinder h r i j = h (r j) i

compose : {A : Type ℓ} {X : Type ℓ′} {f g k : A → X}
  (h : (z : A) → f z ≡ g z) (j : (z : A) → g z ≡ k z)
  {x y : A} (r : x ≡ y)
  → cylinder (λ z → h z ∙ j z) r ≡ paste (cylinder h r) (cylinder j r)
compose h j r = refl

trim : {X : Type ℓ} {x y : X} (p : x ≡ y) → refl ∙ (p ∙ refl) ≡ p
trim p = sym (lUnit (p ∙ refl)) ∙ sym (rUnit p)

trim-square : {X : Type ℓ} {a b c d : X}
  {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
  (z : Box p q r s)
  → change (trim p) (trim q) refl refl
      (paste (λ _ → r) (paste z (λ _ → s))) ≡ z
trim-square {p = p} {q} {r} {s} z =
  fromPathP {A = λ k → Box (trim p k) (trim q k) r s}
    (λ k i j → trim (λ i → z i j) k i)

mark-composite : {X : Type ℓ} {a b c d e f : X}
  {p p′ : a ≡ b} {q q′ : c ≡ d} {r r′ : a ≡ c} {s s′ : b ≡ d}
  {t t′ : b ≡ e} {u u′ : d ≡ f} {v v′ : e ≡ f}
  (ep : p ≡ p′) (eq : q ≡ q′) (er : r ≡ r′) (es : s ≡ s′)
  (et : t ≡ t′) (eu : u ≡ u′) (ev : v ≡ v′)
  (one : Box p q r s) (two : Box t u s v)
  → change (cong₂ _∙_ ep et) (cong₂ _∙_ eq eu) er ev (paste one two)
    ≡ paste (change ep eq er es one) (change et eu es ev two)
mark-composite ep eq er es et eu ev one two = fromPathP
  (λ i → paste (change-filler ep eq er es one i) (change-filler et eu es ev two i))

module Paste {C : Type ℓ} (t b l r : C) where
  before : {l′ : C} → l ≡ l′ → Box refl refl (S.merid l) (S.merid l′)
  before u i j = S.merid (u i) j
  after : {r′ : C} → r ≡ r′ → Box refl refl (sym (S.merid r)) (sym (S.merid r′))
  after v i j = S.merid (v i) (~ j)

  pasted : {l′ r′ : C} (u : l ≡ l′) (v : r ≡ r′)
    → D.SquareAt ((t , b) , (l′ , r)) → D.SquareAt ((t , b) , (l , r′))
  pasted u v inner = change (trim (S.merid t)) (trim (sym (S.merid b))) refl refl
    (paste (before u) (paste inner (after v)))

  same-frame : {l′ r′ : C} (u : l ≡ l′) (v : r ≡ r′)
    (inner : D.SquareAt ((t , b) , (l′ , r)))
    → Path (D.Framed C) (((t , b) , (l , r′)) , pasted u v inner)
        (((t , b) , (l′ , r)) , inner)
  same-frame {l′} {r′} u v inner = J
    (λ l′ u → (r′ : C) (v : r ≡ r′) (inner : D.SquareAt ((t , b) , (l′ , r)))
      → Path (D.Framed C) (((t , b) , (l , r′)) , pasted u v inner)
          (((t , b) , (l′ , r)) , inner))
    (λ r′ v → J
      (λ r′ v → (inner : D.SquareAt ((t , b) , (l , r)))
        → Path (D.Framed C) (((t , b) , (l , r′)) , pasted refl v inner)
            (((t , b) , (l , r)) , inner))
      (λ inner → cong (λ z → ((t , b) , (l , r)) , z) (trim-square inner)) v)
    u r′ v inner

full-square : {C : Type ℓ} (t b l r : C)
  {p₀ : Path (S.Susp C) S.north S.north} {q₀ : Path (S.Susp C) S.south S.south}
  {p₁ : Path (S.Susp C) S.north S.south} {q₁ : Path (S.Susp C) S.south S.north}
  {p₂ : Path (S.Susp C) S.south S.south} {q₂ : Path (S.Susp C) S.north S.north}
  {x : Path (S.Susp C) S.north S.south} {y : Path (S.Susp C) S.south S.north}
  → p₀ ≡ refl → q₀ ≡ refl → p₁ ≡ S.merid t → q₁ ≡ sym (S.merid b)
  → p₂ ≡ refl → q₂ ≡ refl → x ≡ S.merid l → y ≡ sym (S.merid r)
  → Box (p₀ ∙ (p₁ ∙ p₂)) (q₀ ∙ (q₁ ∙ q₂)) x y
  → D.SquareAt ((t , b) , (l , r))
full-square t b l r e₀ f₀ e₁ f₁ e₂ f₂ xl yr z =
  change (trim (S.merid t)) (trim (sym (S.merid b))) refl refl
    (change (cong₂ _∙_ e₀ (cong₂ _∙_ e₁ e₂))
      (cong₂ _∙_ f₀ (cong₂ _∙_ f₁ f₂)) xl yr z)

module ThreePieces {C : Type ℓ} (t b l l′ r r′ : C) (u : l ≡ l′) (v : r ≡ r′)
  {p₀ : Path (S.Susp C) S.north S.north} {q₀ : Path (S.Susp C) S.south S.south}
  {p₁ : Path (S.Susp C) S.north S.south} {q₁ : Path (S.Susp C) S.south S.north}
  {p₂ : Path (S.Susp C) S.south S.south} {q₂ : Path (S.Susp C) S.north S.north}
  {x x′ : Path (S.Susp C) S.north S.south} {y y′ : Path (S.Susp C) S.south S.north}
  (e₀ : p₀ ≡ refl) (f₀ : q₀ ≡ refl)
  (e₁ : p₁ ≡ S.merid t) (f₁ : q₁ ≡ sym (S.merid b))
  (e₂ : p₂ ≡ refl) (f₂ : q₂ ≡ refl)
  (xl : x ≡ S.merid l) (xm : x′ ≡ S.merid l′)
  (ym : y ≡ sym (S.merid r)) (yr : y′ ≡ sym (S.merid r′))
  (pre : Box p₀ q₀ x x′) (mid : Box p₁ q₁ x′ y) (post : Box p₂ q₂ y y′)
  (pre-angle : change e₀ f₀ xl xm pre ≡ Paste.before t b l r u)
  (post-angle : change e₂ f₂ ym yr post ≡ Paste.after t b l r v) where

  center-square : D.SquareAt ((t , b) , (l′ , r))
  center-square = change e₁ f₁ xm ym mid

  full : Box (p₀ ∙ (p₁ ∙ p₂)) (q₀ ∙ (q₁ ∙ q₂)) x y′
    → D.SquareAt ((t , b) , (l , r′))
  full = full-square t b l r′ e₀ f₀ e₁ f₁ e₂ f₂ xl yr

  cancel : (z : Box (p₀ ∙ (p₁ ∙ p₂)) (q₀ ∙ (q₁ ∙ q₂)) x y′)
    → z ≡ paste pre (paste mid post)
    → Path (D.Framed C) (((t , b) , (l , r′)) , full z)
        (((t , b) , (l′ , r)) , center-square)
  cancel z pasting = cong (λ sq → ((t , b) , (l , r′)) , sq)
    (cong (change (trim (S.merid t)) (trim (sym (S.merid b))) refl refl)
      (cong (change (cong₂ _∙_ e₀ (cong₂ _∙_ e₁ e₂))
        (cong₂ _∙_ f₀ (cong₂ _∙_ f₁ f₂)) xl yr) pasting
      ∙ mark-composite e₀ f₀ xl xm (cong₂ _∙_ e₁ e₂) (cong₂ _∙_ f₁ f₂) yr pre (paste mid post)
      ∙ cong₂ paste pre-angle
        (mark-composite e₁ f₁ xm ym e₂ f₂ yr mid post
          ∙ cong (paste center-square) post-angle)))
    ∙ Paste.same-frame t b l r u v center-square
