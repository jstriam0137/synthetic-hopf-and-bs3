{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.FrameComparison where

-- Frame maps need antipodal compatibility only after the actual
-- 2-truncation.  On a simply connected source, one anchored cocycle
-- comparison extends uniquely as far as this construction requires.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; Plane)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.FramePlane using (polar-frame-plane)

private
  variable ℓV ℓW : Level

TruncatedAntipode : {V : Type ℓV} {W : Type ℓW} (a : V → V) (b : W → W)
  → (V → W) → Type (ℓ-max ℓV ℓW)
TruncatedAntipode a b f = (x : _) → Tr.∣_∣ₕ {n = 4} (f (a x)) ≡ Tr.∣ b (f x) ∣ₕ

chart-frame : {V : Type ℓV} {W : Type ℓW} {a : V → V} {b : W → W}
  → (f : V → W) → TruncatedAntipode a b f → Frames.Intrinsic.Frames a → Frames.Intrinsic.Frames b
chart-frame f c (x , u) = f x , cong (Tr.map f) u ∙ c x

chart-frame-equiv : {V : Type ℓV} {W : Type ℓW} {a : V → V} {b : W → W}
  → (f : V ≃ W) → TruncatedAntipode a b (f .fst)
  → Frames.Intrinsic.Frames a ≃ Frames.Intrinsic.Frames b
chart-frame-equiv f c = Σ-cong-equiv f λ x → compEquiv
  (congEquiv (isoToEquiv (Tr.mapCompIso {n = 4} (equivToIso f)))) (compPathrEquiv (c x))

anchored-cocycles : {V : Type ℓV} {W : Type ℓW} {a : V → V} {b : W → W}
  (x₀ : V) (connected : isConnected 3 V) (f : V → W)
  (c d : TruncatedAntipode a b f) → c x₀ ≡ d x₀ → c ≡ d
anchored-cocycles x₀ connected f c d anchor = funExt
  (isConnectedPoint.elim 2 connected
    (λ x → isOfHLevelPath' 2 (isOfHLevelPath' 3 (Tr.isOfHLevelTrunc 4) _ _) _ _)
    (x₀ , anchor))

chart-frame-path : {V : Type ℓV} {W : Type ℓW} {a : V → V} {b : W → W}
  (x₀ : V) (connected : isConnected 3 V) (f g : V → W)
  (c : TruncatedAntipode a b f) (d : TruncatedAntipode a b g)
  (h : f ≡ g) → subst (TruncatedAntipode a b) h c x₀ ≡ d x₀
  → chart-frame {a = a} {b = b} f c ≡ chart-frame {a = a} {b = b} g d
chart-frame-path {a = a} {b = b} x₀ connected f g c d h anchor =
  cong (λ (z : Σ _ (TruncatedAntipode a b)) → chart-frame {a = a} {b = b} (z .fst) (z .snd))
    (ΣPathP (h , toPathP (anchored-cocycles {a = a} {b = b} x₀ connected g (subst (TruncatedAntipode a b) h c) d anchor)))

chart-frame-compare : {V : Type ℓV} {W : Type ℓW} {a : V → V} {b : W → W}
  (x₀ : V) (connected : isConnected 3 V) (f g : V → W)
  (c : TruncatedAntipode a b f) (d : TruncatedAntipode a b g)
  (h : f ≡ g) → subst (TruncatedAntipode a b) h c x₀ ≡ d x₀
  → (z : Frames.Intrinsic.Frames a) → chart-frame {a = a} {b = b} f c z ≡ chart-frame {a = a} {b = b} g d z
chart-frame-compare {a = a} {b = b} x₀ connected f g c d h anchor z =
  funExt⁻ (chart-frame-path {a = a} {b = b} x₀ connected f g c d h anchor) z

polar-marked-base-path : (T : TwoPointSets) (k l : polar-coeff T)
  → polar-circle (T , k) → polar-circle (T , l) → Path polar-base (T , k) (T , l)
polar-marked-base-path T k l u v i = T , (sym u ∙ v) i

ChartAt : {V : Type₀} (a : V → V) → polar-base → Type₀
ChartAt {V = V} a p = Σ[ f ∈ (V → polar-sphere p) ] TruncatedAntipode a (polar-antipode p) f

chart-read : {V : Type₀} {a : V → V} {p : polar-base}
  → ChartAt a p → Frames.Intrinsic.Frames a → Plane
chart-read {a = a} {p = p} f z = polar-frame-plane .fst (p , chart-frame {a = a} {b = polar-antipode p} (f .fst) (f .snd) z)

polar-compare-marked-classes : {V : Type₀} {a : V → V}
  (x₀ : V) (connected : isConnected 3 V) {p q : polar-base} (j : p ≡ q)
  (f : ChartAt a p) (g : ChartAt a q)
  (h : subst (ChartAt a) j f .fst ≡ g .fst)
  (anchor : subst (TruncatedAntipode a (polar-antipode q)) h
    (subst (ChartAt a) j f .snd) x₀ ≡ g .snd x₀)
  → (z : Frames.Intrinsic.Frames a) → chart-read {a = a} {p = p} f z ≡ chart-read {a = a} {p = q} g z
polar-compare-marked-classes {a = a} x₀ connected {p} {q} j f g h anchor z =
  cong (λ (v : Σ polar-base (ChartAt a)) → chart-read {a = a} {p = v .fst} (v .snd) z) (ΣPathP (j , toPathP charts))
  where
  charts : subst (ChartAt a) j f ≡ g
  charts = ΣPathP (h , toPathP (anchored-cocycles {a = a} {b = polar-antipode q} x₀ connected (g .fst)
    (subst (TruncatedAntipode a (polar-antipode q)) h (subst (ChartAt a) j f .snd))
    (g .snd) anchor))
