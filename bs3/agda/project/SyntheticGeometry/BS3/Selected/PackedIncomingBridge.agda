{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PackedIncomingBridge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ScalarReaderBridge as Raw

module Reading {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b c d : X} {z : Y}
  (u : a ≡ b) (v : c ≡ d) (before : a ≡ c) (first : b ≡ d)
  (last : g d ≡ z) (target : g c ≡ z)
  (out : refl ∙ first ≡ first ∙ refl) where

  Source = u ∙ first ≡ before ∙ v
  Calibration = cong g v ∙ (last ∙ refl) ≡ target
  module C (s : Source) = Raw.Reading g u v before first last last target out s
  raw : (s : Source) → Calibration → cong g u ∙ ((cong g first ∙ refl) ∙ last) ≡ (cong g before ∙ refl) ∙ target
  raw s = C.bridge s (sym (lUnit last))

  opaque
    transfer : {s t : Source} {i j : Calibration} → s ≡ t → i ≡ j → raw s i ≡ raw t j
    transfer p q = cong₂ raw p q

    packed : Source → Calibration → cong g u ∙ ((cong g first ∙ refl) ∙ last) ≡ (cong g before ∙ refl) ∙ target
    packed = raw
    expansion : (s : Source) (k : Calibration) → packed s k ≡ raw s k
    expansion s k = refl

  vary : {s t : Source} {i j : Calibration} → s ≡ t → i ≡ j → packed s i ≡ packed t j
  vary p q k = packed (p k) (q k)
