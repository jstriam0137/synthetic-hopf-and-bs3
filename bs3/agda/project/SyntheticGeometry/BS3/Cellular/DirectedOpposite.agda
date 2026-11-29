{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.DirectedOpposite where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr; map; isSet⊎; isEmbedding-inl; isEmbedding-inr)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.DirectedNaturality as N
import SyntheticGeometry.BS3.Cellular.PolygonAdvance as A

module Opposite {ℓ : Level} {V E D : Type ℓ} (setV : isSet V) (setE : isSet E)
  (a : N.System V E D)
  (unique : (d e : D) → N.corner a d ≡ N.corner a e → N.side a d ≡ N.side a e → d ≡ e)
  (rv : V ≃ V) (re : E ≃ E) (rd : D ≃ D)
  (vv : (d : D) → fst rv (N.corner a d) ≡ N.corner a (fst rd d))
  (ee : (d : D) → fst re (N.side a d) ≡ N.side a (fst rd d)) where
  module C = N.System.Chart a
  module Advance = A.Advance (V ⊎ E) (isSet⊎ setV setE) C.next
  h : (V ⊎ E) → (V ⊎ E)
  h = map (fst rv) (fst re)
  inject-left : {x y : V} → Path (V ⊎ E) (inl x) (inl y) → x ≡ y
  inject-left = invEq (cong inl , isEmbedding-inl _ _)
  inject-right : {x y : E} → Path (V ⊎ E) (inr x) (inr y) → x ≡ y
  inject-right = invEq (cong inr , isEmbedding-inr _ _)

  module Period (n : ℕ) (period : (x : V ⊎ E) → Advance.iterate n x ≡ h x) where
    commutes : (x : V ⊎ E) → h (C.next x) ≡ C.next (h x)
    commutes x = sym (period (C.next x)) ∙ Advance.commute n x ∙ cong C.next (period x)
    outgoing-relabels : (x : V ⊎ E)
      → fst rd (fst (N.outgoing a) x) ≡ fst (N.outgoing a) (h x)
    outgoing-relabels (inl v) = unique _ _
      (sym (vv _) ∙ cong (fst rv) (N.corner-beta a v) ∙ sym (N.corner-beta a (fst rv v)))
      (sym (ee _) ∙ inject-right (commutes (inl v)))
    outgoing-relabels (inr e) = unique _ _
      (sym (vv _) ∙ inject-left (commutes (inr e)))
      (sym (ee _) ∙ cong (fst re) (N.side-beta a e) ∙ sym (N.side-beta a (fst re e)))

    module Relabel = N.Square a a rd h commutes (λ d → cong inl (vv d)) (λ d → cong inr (ee d))
    natural : Relabel.Result
    natural = N.General.natural setV setE a rv re rd a h
      (λ _ → refl) (λ _ → refl) vv ee outgoing-relabels commutes
      (λ d → cong inl (vv d)) (λ d → cong inr (ee d))
    live : (z : Advance.Polygon) → Advance.advance n z ≡ F.realize Relabel.directed z
    live = Advance.realized-relabel n h commutes period

    opposite : (z : Advance.Polygon)
      → fst C.directed-chart (Advance.advance n z)
        ≡ F.realize Relabel.incidence (fst C.directed-chart z)
    opposite z = cong (fst C.directed-chart) (live z) ∙ fst natural z

    abstract
      opposite-vertex : (x : V ⊎ E)
        → opposite (G.vertex x) ≡ cong (fst C.directed-chart) (Advance.vertex-path n x)
          ∙ cong G.vertex (period x)
      opposite-vertex x = cong₂ combine
          (Advance.realized-relabel-vertex n h commutes period x) (snd natural x)
        ∙ sym (rUnit (cong (fst C.directed-chart)
          (Advance.vertex-path n x ∙ cong G.vertex (period x))))
        ∙ cong-∙ (fst C.directed-chart) (Advance.vertex-path n x) (cong G.vertex (period x))
        where
        combine : (Advance.advance n (G.vertex x) ≡ G.vertex (h x))
          → Path (R.Realization C.incidence-diagram) (G.vertex (h x)) (G.vertex (h x))
          → fst C.directed-chart (Advance.advance n (G.vertex x)) ≡ G.vertex (h x)
        combine p q = cong (fst C.directed-chart) p ∙ q
