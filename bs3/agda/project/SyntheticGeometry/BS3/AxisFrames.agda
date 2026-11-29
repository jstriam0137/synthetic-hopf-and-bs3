{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.AxisFrames where

-- Intrinsic tangent directions and frames use the truncation of the
-- actual sphere family.  No tangent-circle chart is a construction input.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Functions.Fibration as Fibration
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ; isOfHLevelTrunc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.ConnectedCover
open import SyntheticGeometry.TruncatedMaps
import SyntheticGeometry.BS3.ProjectivePlane as Plane

private
  variable
    ℓ ℓb ℓv : Level

connected-sigma : {B : Type ℓb} (V : B → Type ℓv) (n : ℕ)
  → isConnected n B → ((b : B) → isConnected n (V b))
  → isConnected n (Σ B V)
connected-sigma V n cb cv = isConnectedFun→isConnected n
  (isConnectedComp (λ _ → tt) fst n (isConnected→isConnectedFun n cb)
    (λ b → isConnectedRetractFromIso n
      (equivToIso (Fibration.fiberEquiv V b)) (cv b)))

module Intrinsic {V : Type ℓ} (a : V → V) where
  Direction : V → Type ℓ
  Direction x = Path (∥ V ∥ 4) ∣ x ∣ₕ ∣ a x ∣ₕ

  Frames : Type ℓ
  Frames = Σ V Direction

  forget-direction : Frames → V
  forget-direction = fst

  tangent-groupoid : (x : V) → isGroupoid (Direction x)
  tangent-groupoid x = isOfHLevelPath' 3 (isOfHLevelTrunc 4) _ _

  projection-groupoid-fibres : isOfHLevelFun 3 forget-direction
  projection-groupoid-fibres x = isOfHLevelRespectEquiv 3
    (invEquiv (Fibration.fiberEquiv Direction x)) (tangent-groupoid x)

  frames-connected : isConnected 3 V → isConnected 2 Frames
  frames-connected connected = connected-sigma Direction 2
    (isConnectedSubtr 2 1 connected)
    (λ x → isConnectedPath 2
      (isOfHLevelRespectEquiv 0 (Trunc.truncOfTruncEq 3 1) connected) _ _)

  module CoverComparison = TruncatedMap 3 forget-direction projection-groupoid-fibres

  frame-cover : (w : Frames)
    → Cover 4 Frames ∣ w ∣ₕ ≃ Cover 4 V ∣ w .fst ∣ₕ
  frame-cover w = CoverComparison.cover-equiv ∣ w ∣ₕ

private
  module SpherePlane = TruncatedMap 3 Plane.axis-sphere-to-plane
    (λ y → isOfHLevelSuc 2 (Plane.axis-sphere-to-plane-truncated y))

sphere-connected-cover : (Cover 4 (S₊ 2) ∣ north ∣ₕ , (north , refl)) ≃∙ S₊∙ 3
sphere-connected-cover = compEquiv∙
  (SpherePlane.cover-equiv ∣ north ∣ₕ , refl) Plane.projective-plane-connected-cover

sphere-connected-cover-at : (x : S₊ 2) → PT.∥ Cover 4 (S₊ 2) ∣ x ∣ₕ ≃ S₊ 3 ∥₁
sphere-connected-cover-at x = Trunc.rec PT.squash₁
  (λ p → PT.∣ compEquiv
    (pathToEquiv (cong (λ y → Cover 4 (S₊ 2) ∣ y ∣ₕ) (sym p)))
    (sphere-connected-cover .fst) ∣₁)
  (isConnectedPath 1 (isConnectedSubtr 2 1 (sphereConnected 2)) north x .fst)

local-sphere-cover : {V : Type ℓ} → PT.∥ V ≃ S₊ 2 ∥₁
  → (x : V) → PT.∥ Cover 4 V ∣ x ∣ₕ ≃ S₊ 3 ∥₁
local-sphere-cover {V = V} locally x = PT.rec PT.squash₁
  (λ e → PT.map (compEquiv (Comparison.cover-equiv e ∣ x ∣ₕ))
    (sphere-connected-cover-at (e .fst x))) locally
  where
  module Comparison (e : V ≃ S₊ 2) = TruncatedMap 3 (e .fst)
    (λ y → isContr→isOfHLevel 3 (e .snd .equiv-proof y))

module Family {B : Type ℓb} (V : B → Type ℓv)
  (reflection : (b : B) → V b → V b)
  (locally-spherical : (b : B) → PT.∥ V b ≃ S₊ 2 ∥₁)
  (base-groupoid : isGroupoid B) where

  module At (b : B) = Intrinsic (reflection b)

  FramesAt : B → Type ℓv
  FramesAt b = At.Frames b

  Frames : Type (ℓ-max ℓb ℓv)
  Frames = Σ B FramesAt

  sphere-connected : (b : B) → isConnected 3 (V b)
  sphere-connected b = PT.rec isPropIsContr
    (λ e → isConnectedRetractFromIso 3 (equivToIso e) (sphereConnected 2))
    (locally-spherical b)

  frames-at-connected : (b : B) → isConnected 2 (FramesAt b)
  frames-at-connected b = At.frames-connected b (sphere-connected b)

  frames-connected : isConnected 2 B → isConnected 2 Frames
  frames-connected connected = connected-sigma FramesAt 2 connected frames-at-connected

  frame-inclusion : (b : B) → FramesAt b → Frames
  frame-inclusion b w = b , w

  inclusion-set-fibres : (b : B) → isOfHLevelFun 2 (frame-inclusion b)
  inclusion-set-fibres b = inclusion-truncated FramesAt b 2 base-groupoid

  private
    module Inclusion (b : B) = TruncatedMap 3 (frame-inclusion b)
      (λ w → isOfHLevelSuc 2 (inclusion-set-fibres b w))

  frame-cover-comparison : (w : Frames)
    → Cover 4 Frames ∣ w ∣ₕ ≃ Cover 4 (V (w .fst)) ∣ w .snd .fst ∣ₕ
  frame-cover-comparison (b , w) = compEquiv
    (invEquiv (Inclusion.cover-equiv b ∣ w ∣ₕ)) (At.frame-cover b w)

  frame-cover-sphere : (w : Frames) → PT.∥ Cover 4 Frames ∣ w ∣ₕ ≃ S₊ 3 ∥₁
  frame-cover-sphere w = PT.map (compEquiv (frame-cover-comparison w))
    (local-sphere-cover (locally-spherical (w .fst)) (w .snd .fst))
