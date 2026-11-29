{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.SignDetection where

-- The sign classifier detects every component of a loop in the actual
-- universal polar frame total.  The proof uses its geometric Plane
-- equivalence, the simply connected sphere fibres of Plane, and the
-- connected fibres of the actual sign-forgetting map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; module BoolReflection)
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fibration
open import Cubical.Functions.Surjection using (isSurjection)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
import Cubical.HITs.Join as Join
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.TwoPointSurjection
open import SyntheticGeometry.BS3.ProjectivePlane
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.FramePlane

sign-loops-two : (T : TwoPointSets) → PT.∥ (T ≡ T) ≃ Bool ∥₁
sign-loops-two T = PT.map
  (λ e → compEquiv (invEquiv (Σ≡PropEquiv (λ _ → PT.squash₁)))
    (EquivJ (λ A _ → (A ≡ A) ≃ Bool) (invEquiv BoolReflection.reflectEquiv) e)) (T .snd)

plane-fibre-connected : (T : TwoPointSets) → isConnected 3 (plane-family T)
plane-fibre-connected T = PT.rec isPropIsContr
  (EquivJ (λ A _ → isConnected 3 (Join.join A (Join.join A A)))
    (isConnectedRetractFromIso 3 (equivToIso origin-fiber-sphere) (sphereConnected 2))) (T .snd)

plane-projection-connected : isConnectedFun 3 (fst {B = plane-family})
plane-projection-connected T = isConnectedRetractFromIso 3
  (equivToIso (Fibration.fiberEquiv plane-family T)) (plane-fibre-connected T)

plane-loops-to-signs : (w : Plane) → ∥ w ≡ w ∥ 2 ≃ (w .fst ≡ w .fst)
plane-loops-to-signs w = compEquiv
  (connectedTruncEquiv 2 (cong fst) (isConnectedCong 2 fst plane-projection-connected))
  (Trunc.truncIdempotent≃ 2 (two-point-sets-groupoid (w .fst) (w .fst)))

plane-group-two : (w : Plane) → PT.∥ ∥ w ≡ w ∥ 2 ≃ Bool ∥₁
plane-group-two w = PT.map (compEquiv (plane-loops-to-signs w)) (sign-loops-two (w .fst))

polar-forget-signs : polar-frame-total → TwoPointSets
polar-forget-signs w = w .fst .fst

polar-sphere-model : (b : polar-base) → PT.∥ polar-sphere b ≃ S₊ 2 ∥₁
polar-sphere-model b = PT.map2
  (λ e f → compEquiv (isoToEquiv (Join.Iso→joinIso (equivToIso e) (equivToIso f)))
    (isoToEquiv (IsoSphereJoin 0 1))) (b .fst .snd) (polar-circle-model b)

polar-sphere-connected : (b : polar-base) → isConnected 3 (polar-sphere b)
polar-sphere-connected b = PT.rec isPropIsContr
  (λ e → isConnectedRetractFromIso 3 (equivToIso e) (sphereConnected 2)) (polar-sphere-model b)

polar-frames-connected : (b : polar-base)
  → isConnected 2 (Frames.Intrinsic.Frames (polar-antipode b))
polar-frames-connected b = Frames.Intrinsic.frames-connected (polar-antipode b) (polar-sphere-connected b)

polar-forget-connected : isConnectedFun 2 polar-forget-signs
polar-forget-connected = isConnectedComp fst fst 2
  (λ T → isConnectedRetractFromIso 2 (equivToIso (Fibration.fiberEquiv polar-coeff T))
    (isConnectedSubtr 2 1 (polar-coeff-connected T)))
  (λ b → isConnectedRetractFromIso 2
    (equivToIso (Fibration.fiberEquiv (λ b → Frames.Intrinsic.Frames (polar-antipode b)) b))
    (polar-frames-connected b))

polar-group-two : (w : polar-frame-total) → PT.∥ ∥ w ≡ w ∥ 2 ≃ Bool ∥₁
polar-group-two w = PT.map
  (compEquiv (isoToEquiv (Trunc.mapCompIso (equivToIso (congEquiv polar-frame-plane)))))
  (plane-group-two (polar-frame-plane .fst w))

sign-loop-read : (w : polar-frame-total)
  → ∥ w ≡ w ∥ 2 → polar-forget-signs w ≡ polar-forget-signs w
sign-loop-read w = Trunc.rec (two-point-sets-groupoid _ _) (cong polar-forget-signs)

sign-loop-surjective : (w : polar-frame-total) → isSurjection (sign-loop-read w)
sign-loop-surjective w q = PT.map (λ { (p , h) → ∣ p ∣ₕ , h })
  (isConnectedSuc→isSurjection (isConnectedCong 1 polar-forget-signs polar-forget-connected) q)

polar-sign-detects-loops : (w : polar-frame-total) → isEquiv (sign-loop-read w)
polar-sign-detects-loops w = onto-two-equiv (polar-group-two w)
  (sign-loops-two (polar-forget-signs w)) (sign-loop-read w) (sign-loop-surjective w)

polar-loop-equality : (w : polar-frame-total) (p q : w ≡ w)
  → cong polar-forget-signs p ≡ cong polar-forget-signs q
  → ∣_∣ₕ {n = 2} p ≡ ∣ q ∣ₕ
polar-loop-equality w p q e = sym (retEq (sign-loop-read w , polar-sign-detects-loops w) ∣ p ∣ₕ)
  ∙ cong (invEq (sign-loop-read w , polar-sign-detects-loops w)) e
  ∙ retEq (sign-loop-read w , polar-sign-detects-loops w) ∣ q ∣ₕ
