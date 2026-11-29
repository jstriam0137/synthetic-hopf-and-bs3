{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SharedIncomingGaugeRecovery where

-- Recover the gauge-independent bridge from any one common gauge.
-- This lets simultaneous changes of both faces be compared without
-- imposing a normal form on the common gauge proof itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.SharedIncomingGaugeBridge as Bridge

module Reading {ℓ} {X : Type ℓ} {w x y : X} (p : w ≡ x)
  (common : x ≡ y) where
  module B = Bridge.Reading p common
  recover : {u : x ≡ y} {v : w ≡ y}
    → refl ∙ common ≡ u → p ∙ common ≡ v → p ∙ u ≡ v
  recover outgoing incoming = sym (cong B.whisker outgoing) ∙ B.phi common ∙ incoming

  recover-read : {u : x ≡ y} {v : w ≡ y}
    (outgoing : refl ∙ common ≡ u) (bridge : p ∙ u ≡ v)
    → recover outgoing (B.read outgoing bridge) ≡ bridge
  recover-read outgoing bridge = cong (sym (cong B.whisker outgoing) ∙_)
      (compPathl-cancel (B.phi common) (cong B.whisker outgoing ∙ bridge))
    ∙ compPathl-cancel (sym (cong B.whisker outgoing)) bridge

  module Gauge (raw : x ≡ y) (gauge : raw ≡ common)
    {u : x ≡ y} {v : w ≡ y}
    (out-tail : refl ∙ raw ≡ u) (in-tail : p ∙ raw ≡ v) where
    module G = B.Gauge raw gauge out-tail in-tail
    exact : recover G.outgoing G.incoming ≡ G.bridge
    exact = cong (recover G.outgoing) G.factor ∙ recover-read G.outgoing G.bridge
