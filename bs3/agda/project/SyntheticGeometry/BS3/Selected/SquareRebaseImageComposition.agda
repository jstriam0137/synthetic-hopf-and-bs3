{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseImageComposition where

-- Complete image composition, including the two prescribed raw-square
-- readings.  The only interchange input is the literal checked slide
-- cube; ordinary path naturality carries the intermediate reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeProof as Proof
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image
import SyntheticGeometry.BS3.Selected.SquareRebaseCommonImage as CommonImage

private
  variable ℓ ℓX ℓY ℓZ : Level

  extend : {A : Type ℓ} {x y z w : A}
    (p : x ≡ y) (q : y ≡ z) (r : y ≡ w) (d : x ≡ z)
    → p ∙ q ≡ d → p ∙ r ≡ d ∙ sym q ∙ r
  extend p q r d h = cong (p ∙_) (sym (compPathl-cancel q r))
    ∙ assoc p q (sym q ∙ r)
    ∙ cong (_∙ sym q ∙ r) h

module Diagram {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  {x x′ : I.Frame n s} {y y′ : I.Frame (f n) (f s)}
  {z z′ : I.Frame (g (f n)) (g (f s))}
  (u : x ≡ x′) (v : y ≡ y′) (w : z ≡ z′)
  (i : I.map f x ≡ y) (i′ : I.map f x′ ≡ y′)
  (j : I.map g y ≡ z) (j′ : I.map g y′ ≡ z′)
  (h : cong (I.map f) u ∙ i′ ≡ i ∙ v)
  (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
  (cell : I.Fill x) (mid : I.Fill y) (raw : I.Fill z)
  (α : I.read f i cell ≡ mid) (β : I.read g j mid ≡ raw) where

  module Frames = I.TwoMaps f g u v w i i′ j j′ h k

  f₀ : I.Fill x → I.Fill y
  f₀ = I.read f {u = x} {v = y} i
  f₁ : I.Fill x′ → I.Fill y′
  f₁ = I.read f {u = x′} {v = y′} i′
  g₀ : I.Fill y → I.Fill z
  g₀ = I.read g {u = y} {v = z} j
  g₁ : I.Fill y′ → I.Fill z′
  g₁ = I.read g {u = y′} {v = z′} j′
  V : I.Fill y → I.Fill y′
  V = I.change v
  W : I.Fill z → I.Fill z′
  W = I.change w
  fg₀ : I.Fill x → I.Fill z
  fg₀ = I.read (g ∘ f) {u = x} {v = z} (I.chain f g i j)
  fg₁ : I.Fill x′ → I.Fill z′
  fg₁ = I.read (g ∘ f) {u = x′} {v = z′} (I.chain f g i′ j′)

  old : g₀ (f₀ cell) ≡ fg₀ cell
  old = I.sequential f g i j cell
  new : g₁ (f₁ (I.change u cell)) ≡ fg₁ (I.change u cell)
  new = I.sequential f g i′ j′ (I.change u cell)
  source-slide : f₁ (I.change u cell) ≡ V (f₀ cell)
  source-slide = I.slide f u v i i′ h cell
  target-slide : (a : I.Fill y) → g₁ (V a) ≡ W (g₀ a)
  target-slide = I.slide g v w j j′ k
  direct-slide : fg₁ (I.change u cell) ≡ W (fg₀ cell)
  direct-slide = I.slide (g ∘ f) u w
    (I.chain f g i j) (I.chain f g i′ j′) Frames.pasted cell

  γ : fg₀ cell ≡ raw
  γ = sym old ∙ cong g₀ α ∙ β

  first-image : f₁ (I.change u cell) ≡ V mid
  first-image = Image.image f u v i i′ h cell mid α
  second-image : g₁ (V mid) ≡ W raw
  second-image = Image.image g v w j j′ k mid raw β
  direct-image : fg₁ (I.change u cell) ≡ W raw
  direct-image = Image.image (g ∘ f) u w
    (I.chain f g i j) (I.chain f g i′ j′) Frames.pasted cell raw γ

  private
    first : g₁ (f₁ (I.change u cell)) ≡ g₁ (V (f₀ cell))
    first = cong g₁ source-slide
    along : g₁ (V (f₀ cell)) ≡ g₁ (V mid)
    along = cong (g₁ ∘ V) α
    tail : W (g₀ (f₀ cell)) ≡ W (g₀ mid)
    tail = cong (W ∘ g₀) α
    finish : W (g₀ mid) ≡ W raw
    finish = cong W β

    reading-square : along ∙ target-slide mid
      ≡ target-slide (f₀ cell) ∙ tail
    reading-square = Square→compPath (λ t r → target-slide (α t) r)

    expanded : cong g₁ first-image ∙ second-image
      ≡ (first ∙ along) ∙ (target-slide mid ∙ finish)
    expanded = cong₂ _∙_
        (cong (cong g₁) (Image.image-slide f u v i i′ h cell mid α))
        (Image.image-slide g v w j j′ k mid raw β)
      ∙ cong (_∙ (target-slide mid ∙ finish))
          (congFunct g₁ source-slide (cong V α))

    aligned : (first ∙ along) ∙ (target-slide mid ∙ finish)
      ≡ (first ∙ target-slide (f₀ cell)) ∙ (tail ∙ finish)
    aligned = sym (assoc first along (target-slide mid ∙ finish))
      ∙ cong (first ∙_) (assoc along (target-slide mid) finish)
      ∙ cong (λ p → first ∙ p ∙ finish) reading-square
      ∙ cong (first ∙_) (sym (assoc (target-slide (f₀ cell)) tail finish))
      ∙ assoc first (target-slide (f₀ cell)) (tail ∙ finish)

    switched : (first ∙ target-slide (f₀ cell)) ∙ (tail ∙ finish)
      ≡ (new ∙ direct-slide) ∙ sym (cong W old) ∙ tail ∙ finish
    switched = extend (first ∙ target-slide (f₀ cell)) (cong W old)
      (tail ∙ finish) (new ∙ direct-slide)
      (Proof.interchange f g u v w i i′ j j′ h k cell)

    collect-tail : sym (cong W old) ∙ tail ∙ finish ≡ cong W γ
    collect-tail = sym (congFunct W (sym old) (cong g₀ α ∙ β)
      ∙ cong (cong W (sym old) ∙_) (congFunct W (cong g₀ α) β))

  composition : cong g₁ first-image ∙ second-image ≡ new ∙ direct-image
  composition = expanded ∙ aligned ∙ switched
    ∙ cong ((new ∙ direct-slide) ∙_) collect-tail
    ∙ sym (assoc new direct-slide (cong W γ))
    ∙ cong (new ∙_) (sym (Image.image-slide (g ∘ f) u w
        (I.chain f g i j) (I.chain f g i′ j′) Frames.pasted cell raw γ))

  -- A derived final-gauge readback on this same named composite image.
  -- The original image and composition witnesses above are unchanged.
  module Common (common : I.map (g ∘ f) x′ ≡ z′)
    (δ : I.chain f g i′ j′ ≡ common)
    {final : I.Fill z′} (last : I.change w raw ≡ final) where
    module C = CommonImage.At (g ∘ f) u w (I.chain f g i j) (I.chain f g i′ j′)
      common δ Frames.pasted cell raw γ last
      using (face; adjustment; image; comparison)
    open C public using (face; adjustment; image)
    original : I.read (g ∘ f) common (I.change u cell) ≡ final
    original = sym adjustment ∙ direct-image ∙ last
    comparison : original ≡ image
    comparison = C.comparison

open Diagram public using (composition)
