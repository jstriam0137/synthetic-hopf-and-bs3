{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.WaveRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.BoundaryCochains as BC
import SyntheticGeometry.Cellular.WaveCochains as WC

private
  variable ℓI ℓJ ℓCell ℓQ ℓX ℓA ℓB ℓD : Level

module Sum (I : Type ℓI) (A B D : I → Type ℓCell)
  (f : (t : I) → A t → B t) (g : (t : I) → A t → D t)
  (Z : Pointed ℓX) (k : Σ I A → typ (Ω Z)) where
  module Collect = BC.IndexedPushout I A B D f g
  module Global = BC.Normal Collect.left Collect.right Z
  module Local (t : I) = BC.Normal (f t) (g t) Z
  rule : (t : I) (x : P.Pushout (f t) (g t))
    → Global.cocycle k (fst Collect.flatten (t , x)) ≡ Local.cocycle t (λ a → k (t , a)) x
  rule t (P.inl _) = refl
  rule t (P.inr _) = refl
  rule t (P.push _ _) = refl

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (charts : FT.Flags.RegionCharts I presentation Q) (X : Pointed ℓX)
  (J : Type ℓJ) (m : J → I) where
  module Global = WC.Flags I presentation Q charts X
  module PulledGeometry = FT.Flags J (λ j → presentation (m j)) (λ j → Q (m j))
  forget-region : PulledGeometry.Regions → Global.Regions
  forget-region (j , d) = m j , d
  pull-chart : PulledGeometry.RegionCharts
  pull-chart d = charts (forget-region d)
  module Pulled = WC.Flags J (λ j → presentation (m j)) (λ j → Q (m j)) pull-chart X
  forget : Pulled.Total → Global.Total
  forget (j , x , u) = m j , x , u
  pull : Global.Faces → Pulled.Faces
  pull a d = a (forget-region d)
  forget-boundary : Pulled.Boundary.Boundary → Global.Boundary.Boundary
  forget-boundary (j , e) = m j , e
  chart-rule : (d : PulledGeometry.Regions) (x : _)
    → forget-boundary (fst (Pulled.torus-chart pull-chart) (d , x))
      ≡ fst (Global.torus-chart charts) (forget-region d , x)
  chart-rule (j , d) (theta , q) =
    cong forget-boundary (PulledGeometry.torus-chart-beta pull-chart j d theta q)
    ∙ sym (Global.Geometry.torus-chart-beta charts (m j) d theta q)
  raw-natural : (a : Global.Faces) (b : Pulled.Boundary.Boundary)
    → Pulled.raw (pull a) b ≡ Global.raw a (forget-boundary b)
  raw-natural a b = subst (λ b → Pulled.raw (pull a) b ≡ Global.raw a (forget-boundary b))
    (secEq (Pulled.torus-chart pull-chart) b) (at (fst z) (snd z))
    where
    z = invEq (Pulled.torus-chart pull-chart) b
    at : (d : PulledGeometry.Regions) (x : _)
      → Pulled.raw (pull a) (fst (Pulled.torus-chart pull-chart) (d , x))
        ≡ Global.raw a (forget-boundary (fst (Pulled.torus-chart pull-chart) (d , x)))
    at d x = Pulled.raw-beta (pull a) d x
      ∙ sym (Global.raw-beta a (forget-region d) x)
      ∙ cong (Global.raw a) (sym (chart-rule d x))
  raw-rule : (a : Global.Faces) (j : J) (e : _)
    → Pulled.raw (pull a) (j , e) ≡ Global.raw a (m j , e)
  raw-rule a j e = raw-natural a (j , e)

  module Cocycle (a : Global.Faces) where
    module Local (t : I) = BC.Normal
      (P.PushoutΣL (F.boundary-map (presentation t)) fst (Q t))
      (P.PushoutΣR (F.boundary-map (presentation t)) fst (Q t)) X
    module GlobalSum = Sum I _ _ _
      (λ t → P.PushoutΣL (F.boundary-map (presentation t)) fst (Q t))
      (λ t → P.PushoutΣR (F.boundary-map (presentation t)) fst (Q t)) X (Global.raw a)
    module PulledSum = Sum J _ _ _
      (λ j → P.PushoutΣL (F.boundary-map (presentation (m j))) fst (Q (m j)))
      (λ j → P.PushoutΣR (F.boundary-map (presentation (m j))) fst (Q (m j))) X (Pulled.raw (pull a))
    restriction : Pulled.realize (pull a) ≡ (λ x → Global.realize a (forget x))
    restriction = funExt λ { (j , x , u) →
      PulledSum.rule j (fst (P.ΣPushout≃PushoutΣ (F.boundary-map (presentation (m j))) fst (Q (m j))) (x , u))
      ∙ cong (λ k → Local.cocycle (m j) k
        (fst (P.ΣPushout≃PushoutΣ (F.boundary-map (presentation (m j))) fst (Q (m j))) (x , u)))
        (funExt (raw-rule a j))
      ∙ sym (GlobalSum.rule (m j)
        (fst (P.ΣPushout≃PushoutΣ (F.boundary-map (presentation (m j))) fst (Q (m j))) (x , u))) }
