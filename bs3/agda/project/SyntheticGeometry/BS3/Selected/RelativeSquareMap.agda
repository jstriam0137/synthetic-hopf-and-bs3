{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.RelativeSquareMap where

-- Coherent mapping of the two canonical end caps of an oriented square.
-- The horizontal comparison is extended from its diagonal value over the
-- contractible based path space.  Its diagonal calibration therefore keeps
-- the whole comparison between the vertical and horizontal contractions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma

private variable ℓ ℓ′ ℓP : Level

Oriented : {X : Type ℓ} {x x′ y y′ : X}
  → x ≡ y → x′ ≡ y′ → x ≡ y′ → x′ ≡ y → Type ℓ
Oriented p q r s = Square r (sym s) p (sym q)

vertical : {X : Type ℓ} {x x′ y : X} (p : x ≡ y) (q : x′ ≡ y)
  → Oriented p q p q
vertical p q = compPath→Square refl
horizontal : {X : Type ℓ} {x y y′ : X} (p : x ≡ y) (q : x ≡ y′)
  → Oriented p q q p
horizontal p q = compPath→Square (rCancel p ∙ sym (rCancel q))
switch : {X : Type ℓ} {x y : X} (p : x ≡ y)
  → vertical p p ≡ horizontal p p
switch p = cong compPath→Square (sym (rCancel (rCancel p)))

map-square : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x x′ y y′ : X} {p : x ≡ y} {q : x′ ≡ y′} {r : x ≡ y′} {s : x′ ≡ y}
  → Oriented p q r s
  → Oriented (cong f p) (cong f q) (cong f r) (cong f s)
map-square f sq i j = f (sq i j)

square-roundtrip : {X : Type ℓ} {a b c d : X}
  {p : a ≡ c} {q : b ≡ d} {r : a ≡ b} {s : c ≡ d}
  (sq : Square r s p q) → compPath→Square (Square→compPath sq) ≡ sq
square-roundtrip {p = p} {q} {r} {s} sq h i j = outS
  (hcomp-unique u (inS (Square→compPath sq j i))
    (λ k → inS (hfill (λ t → u (~ t)) (inS (sq i j)) (~ k)))) h
  where u = compPath→Square-faces p q r s i j

private
  vertical-unit : {X : Type ℓ} (x : X) → vertical (refl {x = x}) refl ≡ refl
  vertical-unit x = cong compPath→Square (sym (Square→compPathΩ² refl))
    ∙ square-roundtrip refl

  from-center : {X : Type ℓ} (c : isContr X) (P : X → Type ℓP)
    (x : X) → P x → (y : X) → P y
  from-center c P x p y = subst P (isContr→isProp c x y) p
  from-center-at : {X : Type ℓ} (c : isContr X) (P : X → Type ℓP)
    (x : X) (p : P x) → from-center c P x p x ≡ p
  from-center-at c P x p = cong (λ e → subst P e p)
    (isContr→isOfHLevel 2 c x x (isContr→isProp c x x) refl)
    ∙ transportRefl p

module Mapping {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) where
  private
    Vertical : {x x′ y : X} (p : x ≡ y) (q : x′ ≡ y) → Type ℓ′
    Vertical p q = map-square f (vertical p q) ≡ vertical (cong f p) (cong f q)
    initial : (x : X) {x′ : X} (q : x′ ≡ x) → Vertical refl q
    initial x q = J
      (λ x′ r → map-square f (vertical refl (sym r))
        ≡ vertical refl (sym (cong f r)))
      (cong (map-square f) (vertical-unit x) ∙ sym (vertical-unit (f x))) (sym q)

  vertical-cap : {x x′ y : X} (p : x ≡ y) (q : x′ ≡ y) → Vertical p q
  vertical-cap {x = x} p q = J
    (λ y p → {x′ : X} (q : x′ ≡ y) → Vertical p q) (initial x) p q

  vertical-at-unit : (x : X) → vertical-cap (refl {x = x}) refl
    ≡ cong (map-square f) (vertical-unit x) ∙ sym (vertical-unit (f x))
  vertical-at-unit x = outer ∙ JRefl
    (λ x′ r → map-square f (vertical refl (sym r))
      ≡ vertical refl (sym (cong f r)))
    (cong (map-square f) (vertical-unit x) ∙ sym (vertical-unit (f x)))
    where
    outer : vertical-cap (refl {x = x}) refl ≡ initial x refl
    outer h = JRefl (λ y p → {x′ : X} (q : x′ ≡ y) → Vertical p q)
      (initial x) h refl

  private
    cap-family : {x y : X} (p : x ≡ y) → singl x → Type ℓ′
    cap-family p (z , q) = map-square f (horizontal p q)
      ≡ horizontal (cong f p) (cong f q)
    diagonal-cap : {x y : X} (p : x ≡ y) → cap-family p (y , p)
    diagonal-cap p = sym (cong (map-square f) (switch p))
      ∙ vertical-cap p p ∙ switch (cong f p)

  horizontal-cap : {x y y′ : X} (p : x ≡ y) (q : x ≡ y′)
    → map-square f (horizontal p q) ≡ horizontal (cong f p) (cong f q)
  horizontal-cap {x = x} {y = y} {y′} p q =
    from-center (isContrSingl x) (cap-family p) (y , p) (diagonal-cap p) (y′ , q)

  horizontal-at : {x y : X} (p : x ≡ y)
    → horizontal-cap p p ≡ diagonal-cap p
  horizontal-at {x = x} {y} p =
    from-center-at (isContrSingl x) (cap-family p) (y , p) (diagonal-cap p)

  cap-switch : {x y : X} (p : x ≡ y)
    → vertical-cap p p ∙ switch (cong f p)
      ≡ cong (map-square f) (switch p) ∙ horizontal-cap p p
  cap-switch p = sym
    (cong (cong (map-square f) (switch p) ∙_) (horizontal-at p)
      ∙ compPathl-cancel (cong (map-square f) (switch p))
        (vertical-cap p p ∙ switch (cong f p)))


module Composition {X : Type ℓ} {Y : Type ℓ′} {ℓZ : Level} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) where
  private
    MF = map-square f
    MG = map-square g
    MGF = map-square (g ∘ f)
    splice : {A : Type ℓZ} {a b c d : A} (p : a ≡ b) (q : c ≡ b) (r : b ≡ d)
      → (p ∙ sym q) ∙ (q ∙ r) ≡ p ∙ r
    splice p q r = sym (assoc p (sym q) (q ∙ r))
      ∙ cong (p ∙_) (compPathl-cancel (sym q) r)

  vertical-compose : {x x′ y : X} (p : x ≡ y) (q : x′ ≡ y)
    → cong MG (Mapping.vertical-cap f p q)
        ∙ Mapping.vertical-cap g (cong f p) (cong f q)
      ≡ Mapping.vertical-cap (g ∘ f) p q
  vertical-compose {x = x} p q = J
    (λ y p → {x′ : X} (q : x′ ≡ y)
      → cong MG (Mapping.vertical-cap f p q)
          ∙ Mapping.vertical-cap g (cong f p) (cong f q)
        ≡ Mapping.vertical-cap (g ∘ f) p q)
    (λ {x′} q → J
      (λ x′ r → cong MG (Mapping.vertical-cap f refl (sym r))
          ∙ Mapping.vertical-cap g refl (sym (cong f r))
        ≡ Mapping.vertical-cap (g ∘ f) refl (sym r)) base (sym q)) p q
    where
    uX = vertical-unit x
    uY = vertical-unit (f x)
    uZ = vertical-unit (g (f x))
    base : cong MG (Mapping.vertical-cap f (refl {x = x}) refl)
        ∙ Mapping.vertical-cap g refl refl
      ≡ Mapping.vertical-cap (g ∘ f) refl refl
    base = (λ i → cong MG (Mapping.vertical-at-unit f x i)
        ∙ Mapping.vertical-at-unit g (f x) i)
      ∙ cong (_∙ (cong MG uY ∙ sym uZ)) (cong-∙ MG (cong MF uX) (sym uY))
      ∙ splice (cong MGF uX) (cong MG uY) (sym uZ)
      ∙ sym (Mapping.vertical-at-unit (g ∘ f) x)

  private
    sandwich : {A : Type ℓZ} {a₀ a₁ a₂ a₃ a₄ a₅ : A}
      (a : a₀ ≡ a₁) (b : a₀ ≡ a₂) (c : a₂ ≡ a₃) (d : a₂ ≡ a₄) (e : a₄ ≡ a₅)
      → (sym a ∙ b ∙ c) ∙ (sym c ∙ d ∙ e) ≡ sym a ∙ (b ∙ d) ∙ e
    sandwich a b c d e = sym (assoc (sym a) (b ∙ c) (sym c ∙ d ∙ e))
      ∙ cong (sym a ∙_) (sym (assoc b c (sym c ∙ d ∙ e))
        ∙ cong (b ∙_) (compPathl-cancel c (d ∙ e)) ∙ assoc b d e)

    Horizontal : {x y : X} (p : x ≡ y) → singl x → Type ℓZ
    Horizontal p (z , q) = cong MG (Mapping.horizontal-cap f p q)
        ∙ Mapping.horizontal-cap g (cong f p) (cong f q)
      ≡ Mapping.horizontal-cap (g ∘ f) p q

    diagonal-compose : {x y : X} (p : x ≡ y) → Horizontal p (y , p)
    diagonal-compose p = (λ i → cong MG (Mapping.horizontal-at f p i)
        ∙ Mapping.horizontal-at g (cong f p) i)
      ∙ cong (_∙ (sym Sg ∙ Vg ∙ Sz))
        (cong-∙ MG (sym Sf) (Vf ∙ Sy)
          ∙ cong (sym Sgf ∙_) (cong-∙ MG Vf Sy))
      ∙ sandwich Sgf (cong MG Vf) Sg Vg Sz
      ∙ cong (λ v → sym Sgf ∙ v ∙ Sz) (vertical-compose p p)
      ∙ sym (Mapping.horizontal-at (g ∘ f) p)
      where
      Sf = cong MF (switch p)
      Sy = switch (cong f p)
      Sg = cong MG Sy
      Sgf = cong MGF (switch p)
      Sz = switch (cong (g ∘ f) p)
      Vf = Mapping.vertical-cap f p p
      Vg = Mapping.vertical-cap g (cong f p) (cong f p)

  horizontal-compose : {x y y′ : X} (p : x ≡ y) (q : x ≡ y′)
    → cong MG (Mapping.horizontal-cap f p q)
        ∙ Mapping.horizontal-cap g (cong f p) (cong f q)
      ≡ Mapping.horizontal-cap (g ∘ f) p q
  horizontal-compose {x} {y} {y′} p q =
    from-center (isContrSingl x) (Horizontal p) (y , p) (diagonal-compose p) (y′ , q)

module Sections {A : Type ℓ} (P : A → Type ℓ′)
  (n s : A) (u : P n) (v : P s) where
  Data : Type (ℓ-max ℓ ℓ′)
  Data = Σ ((a : A) → P a) (λ f → (f n ≡ u) × (f s ≡ v))

  fixed-path : (a b : Data) (h : (i : A) → a .fst i ≡ b .fst i)
    → h n ∙ b .snd .fst ≡ a .snd .fst
    → h s ∙ b .snd .snd ≡ a .snd .snd → a ≡ b
  fixed-path a b h hn hs k = (λ i → h i k) ,
    (compPath→Square (hn ∙ rUnit (a .snd .fst)) k ,
     compPath→Square (hs ∙ rUnit (a .snd .snd)) k)

module Labels {A : Type ℓ} {Y : Type ℓ′} {n s : Y} (edge : A → n ≡ s) where
  SquareAt : A → A → A → A → Type ℓ′
  SquareAt a b c d = Oriented (edge a) (edge b) (edge c) (edge d)

  change : {a b c d a′ b′ c′ d′ : A}
    → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′
    → SquareAt a b c d → SquareAt a′ b′ c′ d′
  change p q r s sq = transport (λ i → SquareAt (p i) (q i) (r i) (s i)) sq

  change-vertical : {a b a′ b′ : A} (p : a ≡ a′) (q : b ≡ b′)
    → change p q p q (vertical (edge a) (edge b)) ≡ vertical (edge a′) (edge b′)
  change-vertical p q = fromPathP (λ i → vertical (edge (p i)) (edge (q i)))

  change-horizontal : {a b a′ b′ : A} (p : a ≡ a′) (q : b ≡ b′)
    → change p q q p (horizontal (edge a) (edge b)) ≡ horizontal (edge a′) (edge b′)
  change-horizontal p q = fromPathP (λ i → horizontal (edge (p i)) (edge (q i)))

  mark-vertical : {a b a′ b′ : A} {z : SquareAt a b a b}
    → z ≡ vertical (edge a) (edge b)
    → (p : a ≡ a′) (q r : b ≡ b′) → q ≡ r
    → change p q p r z ≡ vertical (edge a′) (edge b′)
  mark-vertical {a} {b} u p q r h = cong (change p q p r) u
    ∙ cong (λ r → change p q p r (vertical (edge a) (edge b))) (sym h)
    ∙ change-vertical p q

  mark-horizontal : {a b a′ b′ : A} {z : SquareAt a b b a}
    → z ≡ horizontal (edge a) (edge b)
    → (p : a ≡ a′) (q r : b ≡ b′) (s : a ≡ a′) → q ≡ r → s ≡ p
    → change p q r s z ≡ horizontal (edge a′) (edge b′)
  mark-horizontal {a} {b} u p q r s h j = cong (change p q r s) u
    ∙ (λ i → change p q (h (~ i)) (j i) (horizontal (edge a) (edge b)))
    ∙ change-horizontal p q
