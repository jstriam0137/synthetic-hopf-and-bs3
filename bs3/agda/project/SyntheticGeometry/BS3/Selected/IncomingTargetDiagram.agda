{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetDiagram where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ScalarReaderBridge as Core
import SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail as Tail
import SyntheticGeometry.BS3.Selected.ScalarTargetReaderWord as Target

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

  gf = g ∘ f
  core-source = cong (_∙ b) mark ∙ first-square ∙ cong (c ∙_) (sym reading)
  out-cal = cong g bg ∙ (edge ∙ refl)
  in-cal = cong g (cg ∙ dg) ∙ at-end

  module CoreFace = Core.Reading gf u s c b out-cal out-cal in-cal
    (sym (lUnit b) ∙ rUnit b) core-source

  front : cong gf s ∙ (out-cal ∙ refl) ≡ cong gf s ∙ cong g bg ∙ edge
  front = cong (cong gf s ∙_) (cong (_∙ refl) (cong (cong g bg ∙_) (sym (rUnit edge)))
    ∙ sym (rUnit (cong g bg ∙ edge)))
  prefix = front ∙ assoc (cong gf s) (cong g bg) edge ∙ cong (_∙ edge) (sym (congFunct g (cong f s) bg))
  frame = cong (_∙ bg) (cong (cong f) reading) ∙ second-square
  calibration = prefix ∙ cong (λ h → cong g h ∙ edge) frame ∙ cong (cong g (cg ∙ dg) ∙_) change
  core = CoreFace.bridge (sym (lUnit out-cal)) calibration

  paste-square = cong (cong f a ∙_) out-change
    ∙ assoc (cong f a) (cong f b) bg
    ∙ cong (_∙ bg) (sym (congFunct f a b) ∙ cong (cong f) first-square ∙ congFunct f c d)
    ∙ sym (assoc (cong f c) (cong f d) bg)
    ∙ cong (cong f c ∙_) second-square
    ∙ assoc (cong f c) cg dg
    ∙ cong (_∙ dg) (sym inc-change)

  plane-source = cong (λ h → cong f h ∙ out) mark ∙ paste-square
  native = cong g dg ∙ edge
  p-out = refl ∙ edge
  module PlaneOut = Tail.Diagram g refl refl out out edge p-out
    (sym (lUnit out) ∙ rUnit out) (refl ∙ lUnit p-out)
  module PlaneIn = Tail.Diagram g (cong f u) dg inc out edge native plane-source (refl ∙ lUnit native)
  whisker : gf x₁ ≡ z → gf x₀ ≡ z
  whisker h = cong gf u ∙ h
  raw = cong g out ∙ edge
  plane = sym (cong whisker PlaneOut.tail) ∙ cong whisker (sym (lUnit raw)) ∙ PlaneIn.tail

  module OutH = Target.Construction g (cong f b) bg refl bg (sym (rUnit bg))
    edge (edge ∙ refl) (rUnit edge) out
  module InH = Target.Construction g (cong f c) cg dg (cg ∙ dg) refl
    edge at-end change inc

  left = core ∙ InH.word inc-change
  right = cong whisker (OutH.word out-change) ∙ plane
  Statement : Type _
  Statement = left ≡ right
