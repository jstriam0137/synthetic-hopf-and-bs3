{-# OPTIONS --safe --cubical #-}
module Hopf.Comparisons.ComplexFamily where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua; pathToEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.HITs.S1 using (S¹; _·_; rotIsEquiv)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.Homotopy.Hopf as Standard
import Hopf.Spheres.Complex as C
import Hopf.Comparisons.Complex as Comparison

module F = C.Endpoint.F

rotations : (x : S¹) → F.H.μ-eq x ≡ ((x ·_) , rotIsEquiv x)
rotations x = equivEq (funExt (Comparison.clutchingOperation x))

onSuspension : (b : Susp S¹) → F.H.family b ≡ Standard.S¹Hopf.HopfSuspS¹ b
onSuspension north = refl
onSuspension south = refl
onSuspension (merid x j) i = ua (rotations x i) j

family : (b : S₊ 2) → C.family b ≡ Standard.S¹Hopf.HopfSuspS¹ (invEq F.baseEquiv b)
family b = onSuspension (invEq F.baseEquiv b)

private
  baseAction : (b : Susp S¹) → equivFun F.baseEquiv b ≡ b
  baseAction north = refl
  baseAction south = refl
  baseAction (merid x i) = refl

standardFamily : (b : S₊ 2) → C.family b ≡ Standard.S¹Hopf.HopfSuspS¹ b
standardFamily b = family b ∙ cong Standard.S¹Hopf.HopfSuspS¹
  (sym (baseAction (invEq F.baseEquiv b)) ∙ secEq F.baseEquiv b)

fiberComparison : (b : S₊ 2) → fiber C.complexHopf b ≃ Standard.S¹Hopf.HopfSuspS¹ b
fiberComparison b = compEquiv (C.fiberChart b) (pathToEquiv (standardFamily b))

comparisonTotal : S₊ 3 ≃ Standard.S¹Hopf.TotalHopf
comparisonTotal = compEquiv (invEquiv C.totalEquiv)
  (Σ-cong-equiv-snd (λ b → pathToEquiv (standardFamily b)))

overBase : (z : S₊ 3) → fst (equivFun comparisonTotal z) ≡ C.complexHopf z
overBase z = refl
