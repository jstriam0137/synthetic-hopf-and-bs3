{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.TwoMarkedCharts where

-- A complete marked chart path determines the frame projection once
-- the antipodal cocycle is calibrated at its two marked endpoints.
-- The cocycle itself is not declared propositional or erased.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.Assembly as Assembly
import SyntheticGeometry.BS3.Polar.FrameComparison as Compare

module Marked {ℓI ℓX ℓY : Level} {I : Type ℓI} {X : Type ℓX}
  (Y : I → Type ℓY) (src : Bool → X) (dst : (i : I) → Bool → Y i) where

  Maps : Type (ℓ-max ℓI (ℓ-max ℓX ℓY))
  Maps = Σ[ i ∈ I ] Σ[ f ∈ X ≃ Y i ] ((b : Bool) → f .fst (src b) ≡ dst i b)

  path : {i j : I} {f : X ≃ Y i} {g : X ≃ Y j}
    {n : (b : Bool) → f .fst (src b) ≡ dst i b}
    {m : (b : Bool) → g .fst (src b) ≡ dst j b}
    (p : i ≡ j) (q : PathP (λ r → X ≃ Y (p r)) f g)
    (marks : PathP (λ r → (b : Bool) → q r .fst (src b) ≡ dst (p r) b) n m)
    → Path Maps (i , f , n) (j , g , m)
  path p q marks r = p r , q r , marks r

  functions : {i : I} (f g : X ≃ Y i)
    (n : (b : Bool) → f .fst (src b) ≡ dst i b)
    (m : (b : Bool) → g .fst (src b) ≡ dst i b)
    (h : (x : X) → f .fst x ≡ g .fst x)
    (beta : (b : Bool) → h (src b) ∙ m b ≡ n b)
    → Path Maps (i , f , n) (i , g , m)
  functions {i} f g n m h beta r = i ,
    Σ≡Prop (λ f → isPropIsEquiv f) {u = f} {v = g} (funExt h) r ,
    (λ b → compPath→Square (beta b ∙ rUnit (n b)) r)

module Polar {ℓI : Level} {I : Type ℓI}
  (base : I → polar-base) {X : Type₀} (a : X → X)
  (src : Bool → X) (move : a (src true) ≡ src false)
  (connected : isConnected 3 X)
  (dst : (i : I) → Bool → polar-sphere (base i))
  (step : (i : I) → polar-antipode (base i) (dst i true) ≡ dst i false) where

  module M = Marked (λ i → polar-sphere (base i)) src dst
  open M using (Maps)

  Action : Maps → Type₀
  Action r = (x : X) → r .snd .fst .fst (a x)
    ≡ polar-antipode (base (r .fst)) (r .snd .fst .fst x)

  Law : (r : Maps) → Action r → Type₀
  Law r c = cong (r .snd .fst .fst) move ∙ r .snd .snd false
    ≡ c (src true) ∙ (cong (polar-antipode (base (r .fst))) (r .snd .snd true) ∙ step (r .fst))

  chart : (r : Maps) → Action r → PolarChart X a
  chart r c = base (r .fst) , r .snd .fst , c

  private
    same : (r : Maps) (c d : Action r) → Law r c → Law r d
      → (z : Frames.Intrinsic.Frames a)
      → Assembly.chart-to-plane (chart r c) z ≡ Assembly.chart-to-plane (chart r d) z
    same r c d lc ld z = cong
      (λ h → Compare.chart-read {a = a} {p = base (r .fst)} h z) charts
      where
      f = r .snd .fst .fst
      b = polar-antipode (base (r .fst))
      c′ : Compare.TruncatedAntipode a b f
      c′ x = cong (Tr.∣_∣ₕ {n = 4}) (c x)
      d′ : Compare.TruncatedAntipode a b f
      d′ x = cong (Tr.∣_∣ₕ {n = 4}) (d x)
      tail = cong b (r .snd .snd true) ∙ step (r .fst)
      at-mark : c (src true) ≡ d (src true)
      at-mark = invEq (congEquiv (compPathrEquiv tail)) (sym lc ∙ ld)
      charts : (f , c′) ≡ (f , d′)
      charts = ΣPathP (refl , Compare.anchored-cocycles {a = a} {b = b}
        (src true) connected f c′ d′ (cong (cong (Tr.∣_∣ₕ {n = 4})) at-mark))

  compare : (r s : Maps) (p : r ≡ s) (c : Action r) (d : Action s)
    → Law r c → Law s d → (z : Frames.Intrinsic.Frames a)
    → Assembly.chart-to-plane (chart r c) z ≡ Assembly.chart-to-plane (chart s d) z
  compare r s p c d lc ld z = J
    (λ s _ → (d : Action s) → Law s d → Assembly.chart-to-plane (chart r c) z ≡ Assembly.chart-to-plane (chart s d) z)
    (λ d ld → same r c d lc ld z) p d ld
