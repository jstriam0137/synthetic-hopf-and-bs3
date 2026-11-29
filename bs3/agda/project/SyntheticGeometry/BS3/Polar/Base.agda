{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (isOfHLevelTrunc)
open import Cubical.HITs.Susp
import Cubical.HITs.Join as Join
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; two-point-sets-groupoid)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.Polar.CircleTruncation

polar-swap : (T : TwoPointSets) → T .fst ≃ T .fst
polar-swap T = Two.Swap.equivalence (T .fst) (T .snd)

polar-origin : TwoPointSets → Type₀
polar-origin T = Susp (T .fst)

polar-origin-circle : (T : TwoPointSets) → CircleModel (polar-origin T)
polar-origin-circle T = PT.map
  (λ e → compEquiv (isoToEquiv (IsoType→IsoSusp (equivToIso e)))
    (invEquiv S¹≃SuspBool)) (T .snd)

polar-coeff : TwoPointSets → Type₀
polar-coeff T = Coefficient (polar-origin T)

polar-point : (T : TwoPointSets) → polar-coeff T
polar-point T = coefficient-point (polar-origin T)

polar-base : Type₁
polar-base = Σ TwoPointSets polar-coeff

polar-circle : polar-base → Type₀
polar-circle (T , k) = polar-point T ≡ k

polar-radius : (T : TwoPointSets)
  → (polar-origin T , north) ≃∙ ((polar-point T ≡ polar-point T) , refl)
polar-radius T = circle-unit (polar-origin T , north) (polar-origin-circle T)

polar-halfturn : (T : TwoPointSets) → polar-point T ≡ polar-point T
polar-halfturn T = polar-radius T .fst .fst south

polar-sphere : polar-base → Type₀
polar-sphere b = Join.join (b .fst .fst) (polar-circle b)

polar-antipode : (b : polar-base) → polar-sphere b → polar-sphere b
polar-antipode b = Join.join→ (polar-swap (b .fst) .fst) (polar-halfturn (b .fst) ∙_)

polar-frame-total : Type₁
polar-frame-total = Σ polar-base (λ b → Frames.Intrinsic.Frames (polar-antipode b))

polar-base-truncated : isOfHLevel 4 polar-base
polar-base-truncated = isOfHLevelΣ 4 (isOfHLevelSuc 3 two-point-sets-groupoid)
  (λ _ → isOfHLevelTrunc 4)

polar-forget-truncated : {ℓ : Level} (D : Type ℓ) → isGroupoid D
  → (u : D → polar-base) → isOfHLevelFun 3 u
polar-forget-truncated D groupoid u b = isOfHLevelΣ 3 groupoid
  (λ d → isOfHLevelPath' 3 polar-base-truncated (u d) b)

polar-coeff-connected : (T : TwoPointSets) → isConnected 3 (polar-coeff T)
polar-coeff-connected T = coefficient-connected (polar-origin T) (polar-origin-circle T)

polar-circle-model : (b : polar-base) → CircleModel (polar-circle b)
polar-circle-model (T , k) = Trunc.rec PT.squash₁
  (λ p → subst (λ k → CircleModel (polar-point T ≡ k)) p
    (PT.map (compEquiv (invEquiv (polar-radius T .fst))) (polar-origin-circle T)))
  (isConnectedPath 1 (isConnectedSubtr 2 1 (polar-coeff-connected T)) (polar-point T) k .fst)

PolarChart : (V : Type₀) → (V → V) → Type₁
PolarChart V anti = Σ[ b ∈ polar-base ] Σ[ e ∈ V ≃ polar-sphere b ]
  ((v : V) → e .fst (anti v) ≡ polar-antipode b (e .fst v))
