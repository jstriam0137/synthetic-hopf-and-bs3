{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.RotationDegree where

-- A chart component for the actual moving signed flag sphere.  The
-- literal selected-cell cocycle is independent of its positive chamber,
-- by the checked numeric parity calculation and presentation transport.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; true≢false; false≢true)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.HITs.Sn.Base using (S₊)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ChamberCollection as CC
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.ChamberSpikes as Spikes
import SyntheticGeometry.Octahedral.ChamberSpikeCoordinates as Coordinates
import SyntheticGeometry.BS3.Octahedral.NumericConeSphere as Geometry
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates
open import SyntheticGeometry.BS3.Octahedral.MovingSpikes

private
  variable ℓ : Level

test-sound : {A : Type ℓ} (discrete : Discrete A) (x y : A)
  → CC.test discrete x y ≡ true → x ≡ y
test-sound discrete x y with discrete x y
... | yes p = λ _ → p
... | no p = λ q → Empty.rec (false≢true q)

test-complete : {A : Type ℓ} (discrete : Discrete A) (x y : A)
  → x ≡ y → CC.test discrete x y ≡ true
test-complete discrete x y p = subst (λ y → CC.test discrete x y ≡ true) p
  (CC.test-self discrete x)

truth-ext : {a b : Bool} → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
truth-ext {true} {true} f g = refl
truth-ext {true} {false} f g = Empty.rec (false≢true (f refl))
truth-ext {false} {true} f g = Empty.rec (false≢true (g refl))
truth-ext {false} {false} f g = refl

record Mark (T : C.Base) : Type₀ where
  field
    selected : Triangles T
    selector : Triangles T → Bool
    characteristic : (f : Triangles T)
      → (selector f ≡ true → selected ≡ f) × (selected ≡ f → selector f ≡ true)
    orientation : Oriented T selected
open Mark

base-mark : Mark C.origin
selected base-mark = frame-equiv .fst N.T-t00001
selector base-mark v = CC.test D.triangle-discrete N.T-t00001 (invEq frame-equiv v)
characteristic base-mark v .fst p = cong (frame-equiv .fst)
  (test-sound D.triangle-discrete _ _ p) ∙ secEq frame-equiv v
characteristic base-mark v .snd p = test-complete D.triangle-discrete _ _
  (sym (retEq frame-equiv N.T-t00001) ∙ cong (invEq frame-equiv) p)
orientation base-mark .fst = enum-axes .fst S.x₂
orientation base-mark .snd t = cong (λ c → determinant C.origin t c (enum-axes .fst S.x₂))
  (lift-flag-beta N.T-t00001)
  ∙ determinant-at t (lift-flag N.T-t00001) (enum-axes .fst S.x₂)
  ∙ det-beta N.T-t00001 S.x₂ ∙ root-det

local-mark : (T : C.Base) → PT.∥ Mark T ∥₁
local-mark T = PT.rec PT.squash₁ (λ p → PT.∣ subst Mark p base-mark ∣₁)
  (C.T.path-from-origin T)

mark-index : Mark C.origin → N.Triangle
mark-index m = invEq frame-equiv (selected m)

map-characteristic : (m : Mark C.origin) (f : N.Triangle)
  → selector m (subst P.Presentation.Triangle number-path f)
    ≡ CC.test D.triangle-discrete (mark-index m) f
map-characteristic m f = truth-ext
  (λ p → test-complete D.triangle-discrete _ _
    (cong (invEq frame-equiv) (characteristic m _ .fst p) ∙ retEq frame-equiv f))
  (λ p → characteristic m _ .snd (sym (secEq frame-equiv (selected m))
    ∙ cong (frame-equiv .fst) (test-sound D.triangle-discrete _ _ p)))

mark-positive : (m : Mark C.origin) → D.positive (mark-index m) ≡ true
mark-positive m = det-parity n i
  (sym (det-beta n i)
    ∙ cong (λ c → determinant C.origin R.identity c (enum-axes .fst i)) chamber
    ∙ cong (determinant C.origin R.identity (selected m)) (secEq enum-axes k)
    ∙ orientation m .snd R.identity)
  where
  n = mark-index m
  k = orientation m .fst
  i = invEq enum-axes k
  chamber : lift-flag n ≡ selected m
  chamber = sym (lift-flag-beta n) ∙ secEq frame-equiv (selected m)

marked-map : {Y : Type ℓ} (T : C.Base) → Mark T → SphereCode Y → C.FlagFamily T → Y
marked-map T m = spike (Presentation T) (selector m)

marked-in-chart : {Y : Type ℓ} (m : Mark C.origin) (c : SphereCode Y)
  → marked-map C.origin m c ∘ sphere-equiv .fst ≡ Coordinates.Maps.root-spike Y c
marked-in-chart m (y , u) = spike-change number-path (selector m) (y , u)
  ∙ cong (λ s → spike N.presentation s (y , u)) (funExt (map-characteristic m))
  ∙ Spikes.Maps.positive-root (_ , y) (mark-index m) (mark-positive m) u

chamber-chart : C.FlagFamily C.origin ≃ S₊ 2
chamber-chart = compEquiv (invEquiv sphere-equiv) Geometry.numeric-cone-sphere

closed-value : {Y : Type ℓ} → (S₊ 2 → Y) → SphereCode Y
closed-value {Y = Y} g = invEq (Coordinates.Maps.coordinate-equiv Y)
  (g ∘ Geometry.numeric-cone-sphere .fst)

marked-chart : {Y : Type ℓ} (g : S₊ 2 → Y) (m : Mark C.origin)
  → marked-map C.origin m (closed-value g) ≡ g ∘ chamber-chart .fst
marked-chart {Y = Y} g m = funExt λ x →
  cong (marked-map C.origin m (closed-value g)) (sym (secEq sphere-equiv x))
  ∙ funExt⁻ path (invEq sphere-equiv x)
  where
  path : marked-map C.origin m (closed-value g) ∘ sphere-equiv .fst
    ≡ g ∘ Geometry.numeric-cone-sphere .fst
  path = marked-in-chart m (closed-value g)
    ∙ secEq (Coordinates.Maps.coordinate-equiv Y) (g ∘ Geometry.numeric-cone-sphere .fst)

trial : {Y : Type ℓ} (g : S₊ 2 → Y) (T : C.Base) → Mark T → ∥ (C.FlagFamily T → Y) ∥ 2
trial g T m = ∣ marked-map T m (closed-value g) ∣ₕ

trial-constant : {Y : Type ℓ} (g : S₊ 2 → Y) (T : C.Base)
  → (a b : Mark T) → trial g T a ≡ trial g T b
trial-constant {Y = Y} g T = PT.rec
  (isPropΠ2 (λ a b → Trunc.isOfHLevelTrunc 2 _ _))
  (λ p → subst (λ T → (a b : Mark T) → trial g T a ≡ trial g T b) p
    (λ a b → cong ∣_∣ₕ (marked-chart g a ∙ sym (marked-chart g b))))
  (C.T.path-from-origin T)

component : {Y : Type ℓ} (g : S₊ 2 → Y) (T : C.Base) → ∥ (C.FlagFamily T → Y) ∥ 2
component g T = PT.rec→Set (Trunc.isOfHLevelTrunc 2) (trial g T) (trial-constant g T) (local-mark T)

component-charts : {Y : Type ℓ} (g : S₊ 2 → Y) (T : C.Base)
  → PT.∥ Σ[ e ∈ C.FlagFamily T ≃ S₊ 2 ] component g T ≡ ∣ g ∘ e .fst ∣ₕ ∥₁
component-charts g T = PT.rec PT.squash₁
  (λ p → subst (λ T → PT.∥ Σ[ e ∈ C.FlagFamily T ≃ S₊ 2 ]
    component g T ≡ ∣ g ∘ e .fst ∣ₕ ∥₁) p at-origin) (C.T.path-from-origin T)
  where
  at-origin : PT.∥ Σ[ e ∈ C.FlagFamily C.origin ≃ S₊ 2 ]
    component g C.origin ≡ ∣ g ∘ e .fst ∣ₕ ∥₁
  at-origin = PT.∣ chamber-chart , cong
    (PT.rec→Set (Trunc.isOfHLevelTrunc 2) (trial g C.origin) (trial-constant g C.origin))
      (PT.squash₁ (local-mark C.origin) PT.∣ base-mark ∣₁)
    ∙ cong ∣_∣ₕ (marked-chart g base-mark) ∣₁
