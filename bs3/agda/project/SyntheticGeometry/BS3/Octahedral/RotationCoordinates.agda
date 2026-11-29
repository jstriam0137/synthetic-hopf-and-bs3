{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.RotationCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration using (fiberEquiv)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected)
open import SyntheticGeometry.BS3.TorsorCoordinates
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
import SyntheticGeometry.Octahedral.SignedFlags as Flags
import SyntheticGeometry.Octahedral.FlagCoordinates as ConeFlags
import SyntheticGeometry.BS3.Octahedral.FlagSphere as SphereRecognition
open import Cubical.HITs.Sn.Base using (S₊)

module T = Torsors rotation-group

Base : Type₁
Base = T.Torsor

origin : Base
origin = T.origin

base-groupoid : isGroupoid Base
base-groupoid = T.torsors-groupoid

base-connected : isConnected 2 Base
base-connected = T.torsors-connected

rotation-axis-product : (r s : Rotation) (i : Axis)
  → act-axis (compose r s) i ≡ act-axis r (act-axis s i)
rotation-axis-product r s i = cong fst (action-product r s (i , true))
  ∙ action-projects r (act s (i , true))

Axes : Base → Type₀
Axes = T.Coordinates act-axis

Vertices : Base → Type₀
Vertices = T.Coordinates act

forget-sign : (U : Base) → Vertices U → Axes U
forget-sign = T.map-coordinates {actA = act} {actB = act-axis} fst action-projects

Signs : (U : Base) → Axes U → Type₀
Signs U = fiber (forget-sign U)

private
  module EA = T.CoordinatesEquivalence (isSetFin {m = 3}) act-axis (λ _ → refl)
    rotation-axis-product
  module EV = T.CoordinatesEquivalence (isSet× (isSetFin {m = 3}) isSetBool) act
    (λ _ → refl) action-product
  module EF = T.CoordinateFibers (isSet× (isSetFin {m = 3}) isSetBool) (isSetFin {m = 3})
    act act-axis (λ _ → refl) (λ _ → refl) action-product rotation-axis-product fst action-projects

axes-at-origin : Axes origin ≃ Axis
axes-at-origin = EA.coordinate-equiv

vertices-at-origin : Vertices origin ≃ Vertex
vertices-at-origin = EV.coordinate-equiv

signs-at-origin : (i : Axes origin) → Signs origin i ≃ Bool
signs-at-origin i = compEquiv (EF.coordinate-fiber-equiv i)
  (fiberEquiv (λ (_ : Axis) → Bool) (T.evaluate {act = act-axis} i))

axes-locally : (U : Base) → PT.∥ Axes U ≃ Axis ∥₁
axes-locally U = PT.rec PT.squash₁
  (λ p → subst (λ U → PT.∥ Axes U ≃ Axis ∥₁) p (PT.∣ axes-at-origin ∣₁))
  (T.path-from-origin U)

signs-locally : (U : Base) (i : Axes U) → PT.∥ Signs U i ≃ Bool ∥₁
signs-locally U = PT.rec (isPropΠ (λ _ → PT.squash₁))
  (λ p → subst (λ U → (i : Axes U) → PT.∥ Signs U i ≃ Bool ∥₁) p
    (λ i → PT.∣ signs-at-origin i ∣₁))
  (T.path-from-origin U)

SignedShape : Type₁
SignedShape = Σ[ I ∈ Type₀ ] (I → Type₀)

shape : Base → SignedShape
shape U = Axes U , Signs U

shape-path : {I J : Type₀} (L : I → Type₀) (M : J → Type₀)
  (e : I ≃ J) → ((x : I) → L x ≃ M (fst e x)) → (I , L) ≡ (J , M)
shape-path {J = J} L M e = EquivJ
  (λ I e → (L : I → Type₀) (M : J → Type₀)
    → ((x : I) → L x ≃ M (fst e x)) → Path SignedShape (I , L) (J , M))
  (λ L M f → cong (λ N → J , N) (funExt (λ x → ua (f x)))) e L M

axis-to-flags : Axis → Flags.Axis
axis-to-flags fzero = Flags.x₀
axis-to-flags (fsuc fzero) = Flags.x₁
axis-to-flags (fsuc (fsuc fzero)) = Flags.x₂
axis-to-flags (fsuc (fsuc (fsuc ())))

flags-to-axis : Flags.Axis → Axis
flags-to-axis Flags.x₀ = fzero
flags-to-axis Flags.x₁ = fsuc fzero
flags-to-axis Flags.x₂ = fsuc (fsuc fzero)

axis-flags-section : (i : Flags.Axis) → axis-to-flags (flags-to-axis i) ≡ i
axis-flags-section Flags.x₀ = refl
axis-flags-section Flags.x₁ = refl
axis-flags-section Flags.x₂ = refl

axis-flags-retraction : (i : Axis) → flags-to-axis (axis-to-flags i) ≡ i
axis-flags-retraction fzero = refl
axis-flags-retraction (fsuc fzero) = refl
axis-flags-retraction (fsuc (fsuc fzero)) = refl
axis-flags-retraction (fsuc (fsuc (fsuc ())))

axis-flags-equiv : Axis ≃ Flags.Axis
axis-flags-equiv = isoToEquiv
  (iso axis-to-flags flags-to-axis axis-flags-section axis-flags-retraction)

standard-shape : SignedShape
standard-shape = Flags.Axis , (λ _ → Bool)

shape-at-origin : shape origin ≡ standard-shape
shape-at-origin = shape-path (Signs origin) (λ _ → Bool)
  (compEquiv axes-at-origin axis-flags-equiv) signs-at-origin

FlagFamily : Base → Type₀
FlagFamily U = ConeFlags.Signed.ConeRealization (Axes U) (Signs U)

flags-at-origin : FlagFamily origin ≃ ConeFlags.Standard.ConeRealization
flags-at-origin = pathToEquiv
  (cong (λ S → ConeFlags.Signed.ConeRealization (fst S) (snd S)) shape-at-origin)

flags-locally : (U : Base) → PT.∥ FlagFamily U ≃ ConeFlags.Standard.ConeRealization ∥₁
flags-locally U = PT.rec PT.squash₁
  (λ p → subst (λ U → PT.∥ FlagFamily U ≃ ConeFlags.Standard.ConeRealization ∥₁) p
    (PT.∣ flags-at-origin ∣₁)) (T.path-from-origin U)

flags-sphere-at-origin : FlagFamily origin ≃ S₊ 2
flags-sphere-at-origin = compEquiv flags-at-origin SphereRecognition.flag-sphere

flags-locally-spheres : (U : Base) → PT.∥ FlagFamily U ≃ S₊ 2 ∥₁
flags-locally-spheres U = PT.map
  (λ e → compEquiv e SphereRecognition.flag-sphere) (flags-locally U)

vertex-monodromy : (r : Rotation) (v : Vertices origin)
  → fst vertices-at-origin (subst Vertices (T.turn r) v)
    ≡ act r (fst vertices-at-origin v)
vertex-monodromy = T.turn-on-coordinates act

axis-monodromy : (r : Rotation) (i : Axes origin)
  → fst axes-at-origin (subst Axes (T.turn r) i)
    ≡ act-axis r (fst axes-at-origin i)
axis-monodromy = T.turn-on-coordinates act-axis

FlagTotal : Type₁
FlagTotal = Σ Base FlagFamily
