{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SharedIncomingGaugeBridge where

-- Opposite outgoing and incoming faces contain the same gauge only
-- through two left-whiskering maps. Removing that common occurrence
-- leaves a bridge which is entirely independent of the chosen gauge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

module Reading {ℓ} {X : Type ℓ} {w x y : X} (p : w ≡ x)
  (common : x ≡ y) where
  whisker : x ≡ y → w ≡ y
  whisker q = p ∙ q
  phi : (q : x ≡ y) → whisker (refl ∙ q) ≡ whisker q
  phi q = cong whisker (sym (lUnit q))

  read : {u : x ≡ y} {v : w ≡ y}
    → refl ∙ common ≡ u → whisker u ≡ v → whisker common ≡ v
  read outgoing bridge = sym (phi common) ∙ cong whisker outgoing ∙ bridge

  module Gauge (raw : x ≡ y) (gauge : raw ≡ common)
    {u : x ≡ y} {v : w ≡ y}
    (out-tail : refl ∙ raw ≡ u) (in-tail : whisker raw ≡ v) where
    out-head = cong (refl ∙_) (sym gauge)
    in-head = cong whisker (sym gauge)
    outgoing : refl ∙ common ≡ u
    outgoing = out-head ∙ out-tail
    incoming : whisker common ≡ v
    incoming = in-head ∙ in-tail
    bridge : whisker u ≡ v
    bridge = sym (cong whisker out-tail) ∙ phi raw ∙ in-tail
    natural : cong whisker out-head ∙ phi raw ≡ phi common ∙ in-head
    natural = Square→compPath (λ t j → phi (sym gauge t) j)

    readback : read outgoing bridge ≡ incoming
    readback = cong (sym (phi common) ∙_)
        (cong (_∙ bridge) (congFunct whisker out-head out-tail)
        ∙ sym (assoc (cong whisker out-head) (cong whisker out-tail) bridge)
        ∙ cong (cong whisker out-head ∙_)
          (compPathl-cancel (cong whisker out-tail) (phi raw ∙ in-tail)))
      ∙ cong (sym (phi common) ∙_) (assoc (cong whisker out-head) (phi raw) in-tail)
      ∙ cong (λ q → sym (phi common) ∙ q ∙ in-tail) natural
      ∙ cong (sym (phi common) ∙_) (sym (assoc (phi common) in-head in-tail))
      ∙ compPathl-cancel (sym (phi common)) incoming
    factor : incoming ≡ read outgoing bridge
    factor = sym readback

  finish : {u₀ u₁ : x ≡ y} {v₀ v₁ : w ≡ y}
    (out₀ : refl ∙ common ≡ u₀) (out₁ : refl ∙ common ≡ u₁)
    (bridge₀ : whisker u₀ ≡ v₀) (bridge₁ : whisker u₁ ≡ v₁)
    (h : u₀ ≡ u₁) (k : v₀ ≡ v₁)
    → out₀ ∙ h ≡ out₁
    → bridge₀ ∙ k ≡ cong whisker h ∙ bridge₁
    → read out₀ bridge₀ ∙ k ≡ read out₁ bridge₁
  finish out₀ out₁ bridge₀ bridge₁ h k outgoing incoming =
    sym (assoc (sym (phi common)) (cong whisker out₀ ∙ bridge₀) k)
    ∙ cong (sym (phi common) ∙_) (sym (assoc (cong whisker out₀) bridge₀ k))
    ∙ cong (λ q → sym (phi common) ∙ cong whisker out₀ ∙ q) incoming
    ∙ cong (sym (phi common) ∙_)
      (assoc (cong whisker out₀) (cong whisker h) bridge₁)
    ∙ cong (λ q → sym (phi common) ∙ q ∙ bridge₁) (sym (congFunct whisker out₀ h))
    ∙ cong (λ q → sym (phi common) ∙ cong whisker q ∙ bridge₁) outgoing
