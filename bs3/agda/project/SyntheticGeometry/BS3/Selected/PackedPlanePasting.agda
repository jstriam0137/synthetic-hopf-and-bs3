{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PackedPlanePasting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.PairReflectionPasting as Pair
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Turn
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.IncomingTargetDiagram as Incoming

module Paste {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x₀ x₁ x₂ x₃ : X} {y₀ y₁ : Y}
  (a : x₀ ≡ x₁) (b : x₁ ≡ x₂) (c : x₀ ≡ x₃) (d : x₃ ≡ x₂)
  (first-square : a ∙ b ≡ c ∙ d)
  (bg : f x₂ ≡ y₁) (cg : f x₃ ≡ y₀) (dg : y₀ ≡ y₁)
  (second-square : cong f d ∙ bg ≡ cg ∙ dg)
  (out : f x₁ ≡ y₁) (inc : f x₀ ≡ y₀)
  (out-change : out ≡ cong f b ∙ bg) (inc-change : inc ≡ cong f c ∙ cg) where

  source : cong f a ∙ out ≡ inc ∙ dg
  source = cong (cong f a ∙_) out-change
      ∙ assoc (cong f a) (cong f b) bg
      ∙ cong (_∙ bg) (sym (congFunct f a b) ∙ cong (cong f) first-square ∙ congFunct f c d)
      ∙ sym (assoc (cong f c) (cong f d) bg)
      ∙ cong (cong f c ∙_) second-square
      ∙ assoc (cong f c) cg dg
      ∙ cong (_∙ dg) (sym inc-change)

  opaque
    packed : cong f a ∙ out ≡ inc ∙ dg
    packed = source
    expansion : packed ≡ source
    expansion = refl

module Natural {ℓ₀ ℓ₁ ℓ₂} {X : Type ℓ₀} {Y : Type ℓ₁} {Z : Type ℓ₂}
  (f : X → Y) (g : Y → Z) {x y t : X} (p : x ≡ t) (q : y ≡ t) where
  module P = Pair.Diagram f g p q
  module W = Paste (cong g) P.a P.b P.c P.d (Turn.natural f p q)
    P.bg P.cg P.dg (Turn.natural g (cong f p) (cong f q))
    (O.pair-map (g ∘ f) p q) (cong sym (O.pair-map (g ∘ f) q p)) P.outgoing P.incoming
  align : P.pasted ≡ W.packed
  align = sym W.expansion

module Diagram {ℓ₀ ℓ₁ ℓ₂ : Level} {X : Type ℓ₀} {Y : Type ℓ₁} {Z : Type ℓ₂}
  (f : X → Y) (g : Y → Z) {x₀ x₁ x₂ x₃ : X} {y₀ y₁ : Y} {z : Z}
  (u a : x₀ ≡ x₁) (mark : u ≡ a)
  (b : x₁ ≡ x₂) (c : x₀ ≡ x₃) (d s : x₃ ≡ x₂) (reading : s ≡ d)
  (first-square : a ∙ b ≡ c ∙ d)
  (bg : f x₂ ≡ y₁) (cg : f x₃ ≡ y₀) (dg : y₀ ≡ y₁)
  (second-square : cong f d ∙ bg ≡ cg ∙ dg)
  (out : f x₁ ≡ y₁) (inc : f x₀ ≡ y₀)
  (out-change : out ≡ cong f b ∙ bg) (inc-change : inc ≡ cong f c ∙ cg)
  (edge at-end : g y₁ ≡ z) (change : edge ≡ at-end) where
  module D = Incoming.Diagram f g u a mark b c d s reading first-square bg cg dg second-square
    out inc out-change inc-change edge at-end change
  module W = Paste f a b c d first-square bg cg dg second-square out inc out-change inc-change
  head = cong (λ h → cong f h ∙ out) mark
  align : W.packed ≡ D.paste-square
  align = W.expansion
