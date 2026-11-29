{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetReader where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ReflectedBindingCanonical as Binding

module Form {ℓ₀ ℓ₁ ℓ₂} {X : Type ℓ₀} {Y : Type ℓ₁} {Z : Type ℓ₂}
  (f : X → Y) (g : Y → Z) {a b : X} {a′ b′ : Y} {z : Z}
  (d s : a ≡ b) (reading : s ≡ d) (bg : f b ≡ b′) (cg : f a ≡ a′) (dg : a′ ≡ b′)
  (square : cong f d ∙ bg ≡ cg ∙ dg)
  (edge at-end : g b′ ≡ z) (change : edge ≡ at-end) where

  gf = g ∘ f
  out-cal = cong g bg ∙ (edge ∙ refl)
  front : cong gf s ∙ (out-cal ∙ refl) ≡ cong gf s ∙ cong g bg ∙ edge
  front = cong (cong gf s ∙_) (cong (_∙ refl) (cong (cong g bg ∙_) (sym (rUnit edge)))
    ∙ sym (rUnit (cong g bg ∙ edge)))
  prefix = front ∙ assoc (cong gf s) (cong g bg) edge ∙ cong (_∙ edge) (sym (congFunct g (cong f s) bg))
  frame = cong (_∙ bg) (cong (cong f) reading) ∙ square
  word = prefix ∙ cong (λ h → cong g h ∙ edge) frame ∙ cong (cong g (cg ∙ dg) ∙_) change

module Canonical {ℓX ℓY ℓQ ℓZ ℓT}
  {X : Type ℓX} {Y : Type ℓY} {Q : Type ℓQ} {Z : Type ℓZ} {T : Type ℓT}
  (f : X → Y) (arc : Q → Y) (g : Y → Z)
  (read : Q → T) (merid : T → Z) (edge : (q : Q) → g (arc q) ≡ merid (read q))
  {a b : X} {d : Y} (v : Q) (c s : a ≡ b) (source : s ≡ c ∙ refl)
  (outgoing : f b ≡ arc v) (incoming : f a ≡ d) (turn : d ≡ arc v)
  (face : cong f c ∙ outgoing ≡ incoming ∙ turn) where

  module B = Binding.Construction f arc g read merid edge v c s source outgoing incoming turn face
  module F = Form f g c s (source ∙ sym (rUnit c)) outgoing incoming turn face (edge v)
    (B.A.prescribed i1) B.A.prescribed

  compare : B.simple ≡ F.word
  compare = refl
