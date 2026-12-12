{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EvenProjective where

-- K(ℤ,2) has only even cells. Any map to a truncated coefficient
-- space concentrated in an odd degree is therefore null.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.S1 using (isGroupoidS¹)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.Join as Join
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn≃ΩKn+1)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import SyntheticGeometry.PathProjective as PP
import StemSeven.ProjectiveNull as N
open import StemSeven.CoefficientSphere using (Constant; Null)

K = coHomK-ptd 2
X = typ K
o = pt K
module P = PP.Projective X o

odd : ℕ → ℕ
odd zero = 1
odd (suc n) = suc (suc (odd n))

degree : ℕ → ℕ
degree n = suc (odd n)

private
  circle : Iso (typ (Ω K)) (S₊ 1)
  circle = compIso (invIso (equivToIso (Kn≃ΩKn+1 {n = 1}))) (Tr.truncIdempotentIso 3 isGroupoidS¹)
  chart : (n : ℕ) → Iso (P.coordinates n o) (S₊ (odd n))
  chart zero = circle
  chart (suc n) = compIso Join.join-comm
    (compIso (Join.Iso→joinIso circle (chart n)) (IsoSphereJoin 1 (odd n)))

abstract
  small : (n : ℕ) (Y : Type₀) → isConnected (suc (suc n)) Y → Null n Y
  small n Y c f = PT.map (f (ptSn n) ,_) (Dim.sphere n (λ x → f x ≡ f (ptSn n))
    (λ x → isConnectedPath (suc n) c _ _))

module Stages {Y : Type₀} (f : X → Y) where
  module F = N.On K f (f o)
  Base = f o ≡ f o
  Stage : ℕ → Type₀
  Stage n = PT.∥ F.At n ∥₁

  abstract
    start : Stage 0
    start = PT.∣ F.begin refl ∣₁

    step : (n : ℕ) → Null (odd n) Base → Stage n → Stage (suc n)
    step n test = PT.rec PT.squash₁ λ h → PT.map (λ { (z , p) → F.extend n h
      (z , λ u → sym (cong (F.obstruction n h) (Iso.ret (chart n) u))
         ∙ p (Iso.fun (chart n) u)) }) (test (F.obstruction n h ∘ Iso.inv (chart n)))

    finish : (n : ℕ) → isOfHLevel (suc (degree n)) Y → Stage n →
      PT.∥ ((x : X) → f x ≡ f o) ∥₁
    finish n l = PT.map (F.finish n (degree n)
      (isConnectedRetractFromIso (degree n) (chart n) (sphereConnected (odd n)))
      (isConnectedSubtr 2 1 (isConnectedKn 1)) (isOfHLevelPath' (degree n) l _ _))

    by-dimension : (n : ℕ) → isConnected (degree n) Y → Stage n
    by-dimension zero c = start
    by-dimension (suc n) c = step n
      (small (odd n) Base (isConnectedPath (suc (degree n)) c _ _))
      (by-dimension n (isConnectedSubtr (degree n) 2 c))

abstract
  vanish : (n : ℕ) (Y : Type₀) → isConnected (degree n) Y → isOfHLevel (suc (degree n)) Y →
    (f : X → Y) → PT.∥ ((x : X) → f x ≡ f o) ∥₁
  vanish n Y c l f = Stages.finish f n l (Stages.by-dimension f n c)
