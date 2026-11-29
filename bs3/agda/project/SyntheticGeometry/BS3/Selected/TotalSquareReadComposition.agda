{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TotalSquareReadComposition where

-- Compose complete raw frame paths and read their entire dependent cells.
-- The resulting reader is exactly the gamma used by complete normalizer
-- interchange, with the prescribed frame-projection congFunct correction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.DependentReadComposition as Read
import SyntheticGeometry.BS3.Selected.DependentReadMap as Map

private variable ℓX ℓY ℓZ : Level

Total : {X : Type ℓX} → X → X → Type ℓX
Total n s = Σ (I.Frame n s) (λ u → I.Fill u)
post : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  → Total n s → Total (f n) (f s)
post f d .fst = I.map f (d .fst)
post f d .snd = R.map-square f (d .snd)

module Diagram {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  (x : I.Frame n s) (cell : I.Fill x)
  (y : I.Frame (f n) (f s)) (mid : I.Fill y)
  (z : I.Frame (g (f n)) (g (f s))) (raw : I.Fill z)
  (h : post f (x , cell) ≡ (y , mid))
  (q : post g (y , mid) ≡ (z , raw)) where

  YFrame = I.Frame (f n) (f s)
  ZFrame = I.Frame (g (f n)) (g (f s))
  YFill : YFrame → Type ℓY
  YFill = I.Fill
  ZFill : ZFrame → Type ℓZ
  ZFill = I.Fill
  i : I.map f x ≡ y
  i = cong fst h
  j : I.map g y ≡ z
  j = cong fst q
  mapped : post (g ∘ f) (x , cell) ≡ post g (y , mid)
  mapped = cong (post g) h
  pasted : post (g ∘ f) (x , cell) ≡ (z , raw)
  pasted = mapped ∙ q

  α : I.read f i cell ≡ mid
  α = Read.read YFill h
  β : I.read g j mid ≡ raw
  β = Read.read ZFill q
  γ : I.read (g ∘ f) (I.chain f g i j) cell ≡ raw
  γ = sym (I.sequential f g i j cell) ∙ cong (I.read g j) α ∙ β
  projection : cong fst pasted ≡ I.chain f g i j
  projection = congFunct fst mapped q

  mapped-read : Read.read ZFill mapped
    ≡ sym (I.map-change g i (R.map-square f cell)) ∙ cong (R.map-square g) α
  mapped-read = Map.Construction.natural YFill (ZFill ∘ I.map g)
    (λ _ → R.map-square g) h

  private
    square = R.map-square (g ∘ f) cell
    adjust : I.map (g ∘ f) x ≡ z → I.Fill z
    adjust p = I.change p square
    front = cong adjust projection
    map-correction = I.map-change g i (R.map-square f cell)
    map-part = cong (I.change j) map-correction
    combined-change = I.compose-change (cong (I.map g) i) j square
    composite = sym combined-change
    along = cong (I.read g j) α

    collect : composite ∙ (sym map-part ∙ along) ∙ β ≡ γ
    collect = cong (composite ∙_) (sym (assoc (sym map-part) along β))
      ∙ assoc composite (sym map-part) (along ∙ β)
      ∙ cong (_∙ (along ∙ β)) (sym (symDistr map-part combined-change))

  readback : Read.read ZFill pasted ≡ cong adjust projection ∙ γ
  readback = Read.composition ZFill mapped q
    ∙ cong (λ p → front ∙ composite ∙ cong (I.change j) p ∙ β) mapped-read
    ∙ cong (λ p → front ∙ composite ∙ p ∙ β)
      (congFunct (I.change j) (sym map-correction) (cong (R.map-square g) α))
    ∙ cong (front ∙_) collect
