{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.OrbitTorusReading where

-- The reading is the inverse of transport in the actual contractible
-- orbit bundle.  Its selected sphere coordinate is built from the same
-- joined phases and the retained Hopf projection.  The baseline sphere
-- coordinate is related by an explicit pointed comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.ConnectedCover as Cover
import SyntheticGeometry.BS3.TorusFiber as Transport
import SyntheticGeometry.BS3.Polar.JoinMaps as JoinMap
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.TruncatedMaps
open import SyntheticGeometry.BS3.Selected.HopfStage
  using (C; C-point; join-circles-sphere3; inverse-point)
import SyntheticGeometry.BS3.Selected.TorusHopfCoordinates as Phase
import SyntheticGeometry.BS3.Selected.QuaternionicTorusAction as Action
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveCoverChart as Hemisphere
import SyntheticGeometry.BS3.Selected.QuaternionicTorusDescent as Descent

surface-coordinate : (S.Susp C , S.north) ≃∙ S₊∙ 2
surface-coordinate = compEquiv∙ Hopf.base-coordinate Hemisphere.coordinate

plane-projection : S.Susp C → Plane
plane-projection b = axis-sphere-to-plane (surface-coordinate .fst .fst b)
plane-projection-point : plane-projection S.north ≡ plane-point
plane-projection-point = refl
plane-projection-readback : (b : S.Susp C)
  → plane-projection b ≡ Hemisphere.cover (Hopf.base-coordinate .fst .fst b)
plane-projection-readback b = Hemisphere.cover-readback (Hopf.base-coordinate .fst .fst b)

private
  projection-set : isOfHLevelFun 2 plane-projection
  projection-set = truncated-composite 2 (surface-coordinate .fst .fst) axis-sphere-to-plane
    (λ y → isContr→isOfHLevel 2 (surface-coordinate .fst .snd .equiv-proof y))
    axis-sphere-to-plane-truncated
  module Comparison = Cover.TruncatedMap 3 plane-projection
    (λ y → isOfHLevelSuc 2 (projection-set y)) using (cover-equiv)

phase-chart : (k : Phase.K)
  → Phase.Fiber k ≃ Cover.Cover 4 Plane (Tr.map plane-projection k)
phase-chart k = compEquiv (Phase.At.joined-phase k) (Comparison.cover-equiv k)

coordinate-equivalence : S₊ 3 ≃ Phase.Fiber Phase.point
coordinate-equivalence = compEquiv (invEquiv (join-circles-sphere3 .fst))
  (JoinMap.map-equiv (Phase.phase-coordinate .fst) (Phase.phase-coordinate .fst))
coordinate-readback : (x : S₊ 3)
  → coordinate-equivalence .fst x ≡ Action.coordinate x
coordinate-readback x = refl

private
  coordinate-point : Action.coordinate (ptSn 3) ≡ J.inl refl
  coordinate-point = cong (J.join→ (Phase.phase-coordinate .fst .fst) (Phase.phase-coordinate .fst .fst))
      inverse-point
    ∙ cong J.inl (Phase.phase-coordinate .snd)
  to-paths : Σ (S.Susp C) (Phase.At.H.Family Phase.point)
    → Cover.Cover 4 (S.Susp C) Phase.point
  to-paths (b , u) = b , Phase.At.phase-to-paths Phase.point b u
  joined-point : Phase.At.joined-phase Phase.point .fst (Action.coordinate (ptSn 3))
    ≡ (S.north , refl)
  joined-point = cong (Phase.At.joined-phase Phase.point .fst) coordinate-point
    ∙ cong to-paths (retEq (Phase.At.H.total Phase.point) (S.north , refl))

selected-cover : S₊∙ 3 ≃∙
  (Cover.Cover 4 Plane Tr.∣ plane-point ∣ₕ , (plane-point , refl))
selected-cover .fst = compEquiv coordinate-equivalence (phase-chart Phase.point)
selected-cover .snd = cong (Comparison.cover-equiv Phase.point .fst) joined-point

selected-cover-projection : (x : S₊ 3)
  → selected-cover .fst .fst x .fst ≡ Hemisphere.cover (Hopf.sphere-eta .fst x)
selected-cover-projection x = cong plane-projection
    (Phase.joined-phase-preserves-projection (invEq (join-circles-sphere3 .fst) x))
  ∙ plane-projection-readback _

baseline-coordinate : S₊∙ 3 ≃∙ S₊∙ 3
baseline-coordinate = compEquiv∙ selected-cover projective-plane-connected-cover

module PlaneVertex {ℓB ℓP : Level} (B : Pointed ℓB) (P : typ B → Type ℓP)
  (contract : isContr (Σ (typ B) P)) (p₀ : P (pt B))
  (plane : Tr.∥ Plane ∥ 4 → typ B) (plane-pointed : plane Tr.∣ plane-point ∣ ≡ pt B)
  (plane-chart : (b : Tr.∥ Plane ∥ 4) → P (plane b) ≃ Cover.Cover 4 Plane b)
  (plane-point-chart : plane-chart Tr.∣ plane-point ∣ .fst (subst P (sym plane-pointed) p₀)
    ≡ (plane-point , refl)) where

  module T = Transport.Family P (pt B) p₀ contract using (transport-equiv)

  torus : Phase.K → typ B
  torus k = plane (Tr.map plane-projection k)

  chart : (k : Phase.K) → Phase.Fiber k ≃ P (torus k)
  chart k = compEquiv (phase-chart k) (invEquiv (plane-chart (Tr.map plane-projection k)))

  read : (k : Phase.K) → Phase.Fiber k → pt B ≡ torus k
  read k u = invEq (T.transport-equiv (torus k)) (chart k .fst u)

  private
    read-loop : P (torus Phase.point) ≃ typ (Ω B)
    read-loop = compEquiv (invEquiv (T.transport-equiv (torus Phase.point)))
      (compPathrEquiv plane-pointed)

    chart-point : invEq (plane-chart Tr.∣ plane-point ∣) (plane-point , refl)
      ≡ subst P (sym plane-pointed) p₀
    chart-point = sym (cong (invEq (plane-chart Tr.∣ plane-point ∣)) plane-point-chart)
      ∙ retEq (plane-chart Tr.∣ plane-point ∣) (subst P (sym plane-pointed) p₀)

  plane-loops : (Cover.Cover 4 Plane Tr.∣ plane-point ∣ , (plane-point , refl)) ≃∙ Ω B
  plane-loops .fst = compEquiv (invEquiv (plane-chart Tr.∣ plane-point ∣)) read-loop
  plane-loops .snd = cong (_∙ plane-pointed)
      (cong (invEq (T.transport-equiv (torus Phase.point))) chart-point
        ∙ retEq (T.transport-equiv (torus Phase.point)) (sym plane-pointed))
    ∙ lCancel plane-pointed

  selected : S₊∙ 3 ≃∙ Ω B
  selected = compEquiv∙ selected-cover plane-loops

  read-at : (x : S₊ 3)
    → read Phase.point (Action.coordinate x) ∙ plane-pointed ≡ selected .fst .fst x
  read-at x = refl

  baseline : S₊∙ 3 ≃∙ Ω B
  baseline = compEquiv∙ (invEquiv∙ projective-plane-connected-cover) plane-loops

  baseline-readback : (x : S₊ 3)
    → baseline .fst .fst (baseline-coordinate .fst .fst x) ≡ selected .fst .fst x
  baseline-readback x = cong (plane-loops .fst .fst)
    (retEq (projective-plane-connected-cover .fst) (selected-cover .fst .fst x))

  pointed-baseline-comparison :
    ≃∙map baseline ∘∙ ≃∙map baseline-coordinate ≡ ≃∙map selected
  pointed-baseline-comparison = →∙Homogeneous≡ (isHomogeneousPath (typ B) refl)
    (funExt baseline-readback)

  open Descent.Selected B selected torus plane-pointed read read-at public
    using (on-total; on-sphere; factor; middle-square; difference; square)
