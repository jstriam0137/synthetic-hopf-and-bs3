{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeBase where

-- The literal all-reflexive frame case of normalizer interchange.
-- Its proof uses the exact map-change composition and rebasing
-- associativity cubes, together with ordinary path naturality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.SquareMapChangeComposition as MapComposition
import SyntheticGeometry.BS3.Selected.SquareChangeAssociativity as ChangeAssociativity

private
  variable ℓ ℓX ℓY ℓZ : Level

  erase-loop : {X : Type ℓ} {a b c : X} (p : a ≡ b) (q : b ≡ c)
    → p ∙ q ∙ refl ∙ sym q ≡ p
  erase-loop p q = cong (p ∙_)
      (cong (q ∙_) (sym (lUnit (sym q))) ∙ rCancel q)
    ∙ sym (rUnit p)

  ripple : {X : Type ℓ} {x y z : X} (a : x ≡ y) (b : y ≡ z)
    → a ∙ b ∙ refl ∙ sym b ∙ sym a ∙ refl ∙ a ≡ a
  ripple a b = cong (λ p → a ∙ b ∙ p)
      (sym (lUnit (sym b ∙ sym a ∙ refl ∙ a)))
    ∙ cong (λ p → a ∙ b ∙ sym b ∙ sym a ∙ p) (sym (lUnit a))
    ∙ cong (a ∙_) (compPathl-cancel b (sym a ∙ a))
    ∙ compPathl-cancel a a

  cancel-tail : {X : Type ℓ} {x y z w : X}
    (a : x ≡ y) (b : y ≡ z) (c : z ≡ w)
    → (a ∙ b ∙ c) ∙ sym c ∙ sym b ≡ a
  cancel-tail a b c = sym (assoc a (b ∙ c) (sym c ∙ sym b))
    ∙ cong (a ∙_) (sym (assoc b c (sym c ∙ sym b)))
    ∙ cong (λ p → a ∙ b ∙ p) (compPathl-cancel c (sym b))
    ∙ cong (a ∙_) (rCancel b)
    ∙ sym (rUnit a)

  rectangle : {X : Type ℓ} {x₀ x₁ x₂ x₃ x₄ : X}
    (a : x₀ ≡ x₁) (b : x₁ ≡ x₂) (c : x₂ ≡ x₃)
    (d : x₀ ≡ x₄) (e : x₄ ≡ x₃)
    → a ∙ b ∙ c ≡ d ∙ e → e ∙ sym c ∙ sym b ≡ sym d ∙ a
  rectangle a b c d e h = cong (λ p → p ∙ sym c ∙ sym b)
      (sym (compPathl-cancel (sym d) e))
    ∙ sym (assoc (sym d) (d ∙ e) (sym c ∙ sym b))
    ∙ cong (sym d ∙_) (cong (λ p → p ∙ sym c ∙ sym b) (sym h))
    ∙ cong (sym d ∙_) (cancel-tail a b c)

  homotopy-conjugate : {X : Type ℓX} {Y : Type ℓY} (f g : X → Y)
    (h : (x : X) → f x ≡ g x) {x y : X} (p : x ≡ y)
    → h x ∙ cong g p ∙ sym (h y) ≡ cong f p
  homotopy-conjugate f g h {x} {y} p = assoc (h x) (cong g p) (sym (h y))
    ∙ cong (_∙ sym (h y)) (sym (Square→compPath (λ t u → h (p t) u)))
    ∙ compPathr-cancel (sym (h y)) (cong f p)

simple-slide : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x : I.Frame n s} (z : I.Fill x)
  → I.slide f {x = x} {x′ = x} {y = I.map f x} {y′ = I.map f x}
      refl refl refl refl refl z
    ≡ cong (I.change {u = I.map f x} {v = I.map f x} refl)
      (I.map-change f {u = x} {v = x} refl z)
simple-slide f {x = x} z = erase-loop
  (cong (I.change {u = I.map f x} {v = I.map f x} refl)
    (I.map-change f {u = x} {v = x} refl z))
  (I.compose-change {u = I.map f x} {v = I.map f x} {w = I.map f x}
    refl refl (R.map-square f z))

module Reflexive {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X} (x : I.Frame n s) (z : I.Fill x) where
  rx : x ≡ x
  rx = refl
  ry : I.map f x ≡ I.map f x
  ry = refl
  rz : I.map (g ∘ f) x ≡ I.map (g ∘ f) x
  rz = refl
  point : I.map (g ∘ f) x ≡ I.map (g ∘ f) x
  point = rz ∙ rz
  module D = I.TwoMaps f g {x = x} rx ry rz ry ry rz rz refl refl

  FX : Type ℓX
  FX = I.Fill x
  FY : Type ℓY
  FY = I.Fill (I.map f x)
  FZ : Type ℓZ
  FZ = I.Fill (I.map (g ∘ f) x)
  F : FX → FY
  F = R.map-square f
  G : FY → FZ
  G = R.map-square g
  HX : FX → FX
  HX = I.change rx
  HY : FY → FY
  HY = I.change ry
  HZ : FZ → FZ
  HZ = I.change rz
  PZ : FZ → FZ
  PZ = I.change point
  Mf : (a : FX) → F (HX a) ≡ HY (F a)
  Mf a = I.map-change f rx a
  Mg : (a : FY) → G (HY a) ≡ HZ (G a)
  Mg a = I.map-change g ry a
  Mfg : (a : FX) → G (F (HX a)) ≡ HZ (G (F a))
  Mfg a = I.map-change (g ∘ f) rx a
  C : (a : FZ) → HZ (HZ a) ≡ PZ a
  C a = I.compose-change rz rz a

  private
    w : FZ
    w = G (F z)
    p₁ = cong (HZ ∘ G ∘ HY) (Mf z)
    p₂ = cong HZ (Mg (HY (F z)))
    p₃ = cong (HZ ∘ HZ) (Mg (F z))
    p₄ = cong HZ (C w)
    q₁ = cong HZ (Mg (F (HX z)))
    q₂ = cong (HZ ∘ HZ) (Mfg z)

    pasted-refl : D.pasted ≡ assoc rz rz rz
    pasted-refl = ripple (assoc rz rz rz)
      (cong (_∙ rz) (sym (congFunct (I.map g) ry ry)))

    whole-commute : (a : FZ)
      → I.compose-change rz point a
        ∙ cong (λ p → I.change p a) (assoc rz rz rz)
        ∙ sym (I.compose-change point rz a)
      ≡ sym (C (HZ a)) ∙ cong HZ (C a)
    whole-commute a = rectangle (cong HZ (C a))
      (I.compose-change point rz a)
      (sym (cong (λ p → I.change p a) (assoc rz rz rz)))
      (C (HZ a)) (I.compose-change rz point a)
      (ChangeAssociativity.associate
        {p₀ = cong (g ∘ f) (x I.top)} {q₀ = cong (g ∘ f) (x I.bottom)}
        {r₀ = cong (g ∘ f) (x I.outgoing)} {t₀ = cong (g ∘ f) (x I.incoming)}
        refl refl refl refl refl refl refl refl refl refl refl refl a)

    point-slide : I.slide (g ∘ f) rx rz point point D.pasted z
      ≡ cong PZ (Mfg z) ∙ sym (C (HZ w)) ∙ p₄
    point-slide = cong
        (λ h → I.slide (g ∘ f) rx rz point point h z) pasted-refl
      ∙ cong (cong PZ (Mfg z) ∙_) (whole-commute w)

    Left : HZ (G (HY (F (HX z)))) ≡ HZ (PZ w)
    Left = (cong ((HZ ∘ G)) (I.slide f rx ry ry ry refl z)
        ∙ I.slide g ry rz rz rz refl (HY (F z)))
      ∙ cong HZ (I.sequential f g {x = x} {y = I.map f x} {w = I.map (g ∘ f) x} ry rz z)
    Right : HZ (G (HY (F (HX z)))) ≡ HZ (PZ w)
    Right = I.sequential f g {x = x} {y = I.map f x} {w = I.map (g ∘ f) x} ry rz (HX z)
      ∙ I.slide (g ∘ f) rx rz point point D.pasted z
    left-normal : Left ≡ (p₁ ∙ p₂ ∙ p₃) ∙ p₄
    left-normal = cong₂
        (λ a b → (a ∙ b) ∙ cong HZ (I.sequential f g {x = x} {y = I.map f x} {w = I.map (g ∘ f) x} ry rz z))
        (cong (cong ((HZ ∘ G))) (simple-slide f {x = x} z))
        (simple-slide g {x = I.map f x} (HY (F z)))
      ∙ cong ((p₁ ∙ p₂) ∙_) (congFunct HZ (cong HZ (Mg (F z))) (C w))
      ∙ assoc (p₁ ∙ p₂) p₃ p₄
      ∙ cong (_∙ p₄) (sym (assoc p₁ p₂ p₃))

    right-normal : Right ≡ (q₁ ∙ q₂) ∙ p₄
    right-normal = cong (I.sequential f g {x = x} {y = I.map f x} {w = I.map (g ∘ f) x} ry rz (HX z) ∙_) point-slide
      ∙ sym (assoc q₁ (C (G (F (HX z)))) (cong PZ (Mfg z) ∙ sym (C (HZ w)) ∙ p₄))
      ∙ cong (q₁ ∙_) (cong (C (G (F (HX z))) ∙_)
          (assoc (cong PZ (Mfg z)) (sym (C (HZ w))) p₄))
      ∙ cong (q₁ ∙_) (assoc (C (G (F (HX z))))
          (cong PZ (Mfg z) ∙ sym (C (HZ w))) p₄)
      ∙ cong (q₁ ∙_) (cong (_∙ p₄) (homotopy-conjugate (HZ ∘ HZ) PZ C (Mfg z)))
      ∙ assoc q₁ q₂ p₄

    natural-g : cong (G ∘ HY) (Mf z) ∙ Mg (HY (F z))
      ≡ Mg (F (HX z)) ∙ cong HZ (cong G (Mf z))
    natural-g = Square→compPath (λ t u → Mg (Mf z t) u)

    prefix : p₁ ∙ p₂ ∙ p₃ ≡ q₁ ∙ q₂
    prefix = assoc p₁ p₂ p₃
      ∙ cong (_∙ p₃) (sym (congFunct HZ (cong (G ∘ HY) (Mf z)) (Mg (HY (F z)))))
      ∙ cong (_∙ p₃) (cong (cong HZ) natural-g)
      ∙ cong (_∙ p₃) (congFunct HZ (Mg (F (HX z))) (cong HZ (cong G (Mf z))))
      ∙ sym (assoc q₁ (cong (HZ ∘ HZ) (cong G (Mf z))) p₃)
      ∙ cong (q₁ ∙_) (sym (congFunct (HZ ∘ HZ) (cong G (Mf z)) (Mg (F z))))
      ∙ cong (λ p → q₁ ∙ cong (HZ ∘ HZ) p)
          (MapComposition.compose f g
            {p = x I.top} {q = x I.bottom} {r = x I.outgoing} {t = x I.incoming}
            refl refl refl refl z)

  proof : D.Interchange z
  proof = left-normal ∙ cong (_∙ p₄) prefix ∙ sym right-normal
