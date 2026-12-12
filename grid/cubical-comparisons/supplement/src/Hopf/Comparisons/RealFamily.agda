{-# OPTIONS --safe --cubical #-}
module Hopf.Comparisons.RealFamily where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua; uaIdEquiv; pathToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv; _⊕_)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.Homotopy.HSpace using (HSpace)
import Hopf.Spheres.Real as R
import Hopf.Homotopy.RealSign as Sign

-- Normalize sign multiplication before comparing the two covers.
private
  inverseIdentity : (e : Bool ≃ Bool) → ((x : Bool) → equivFun e x ≡ x) →
    (x : Bool) → invEq e x ≡ x
  inverseIdentity e h x = sym (h (invEq e x)) ∙ secEq e x

  module N = R.Endpoint.N
  left : (x : Bool) → equivFun N.L x ≡ x
  left = R.rawSign true

  right : (x : Bool) → equivFun N.R x ≡ x
  right x = R.rawSign x true ∙ Sign.real-right-unit x

normalizedSign : (x y : Bool) → R.multiply x y ≡ Sign.real-multiply x y
normalizedSign x y =
  inverseIdentity N.L left (R.Raw.multiply (invEq N.R (equivFun N.L x)) y)
  ∙ R.rawSign (invEq N.R (equivFun N.L x)) y
  ∙ cong (λ z → Sign.real-multiply z y)
      (inverseIdentity N.R right (equivFun N.L x) ∙ left x)

private
  signXor : (x y : Bool) → not (Sign.real-multiply x y) ≡ not x ⊕ not y
  signXor false false = refl
  signXor false true = refl
  signXor true false = refl
  signXor true true = refl

xorComparison : (x y : Bool) → not (R.multiply x y) ≡ not x ⊕ not y
xorComparison x y = cong not (normalizedSign x y) ∙ signXor x y

doubleCover : S¹ → Type₀
doubleCover base = Bool
doubleCover (loop i) = ua notEquiv i

module F = R.Endpoint.F

private
  signFlip : (x : Bool) → Sign.real-multiply x false ≡ not x
  signFlip false = refl
  signFlip true = refl

  negativeTranslation : F.H.μ-eq false ≡ notEquiv
  negativeTranslation = equivEq (funExt λ x → normalizedSign x false ∙ signFlip x)

  positiveTranslation : F.H.μ-eq true ≡ idEquiv Bool
  positiveTranslation = equivEq (funExt (HSpace.μᵣ R.realHSpace))

onSuspension : (s : Susp Bool) → F.H.family s ≡ doubleCover (equivFun F.baseEquiv s)
onSuspension north = refl
onSuspension south = refl
onSuspension (merid false j) i = ua (negativeTranslation i) j
onSuspension (merid true j) i = (cong ua positiveTranslation ∙ uaIdEquiv) i j

family : (b : S¹) → R.family b ≡ doubleCover b
family b = onSuspension (invEq F.baseEquiv b) ∙ cong doubleCover (secEq F.baseEquiv b)

fiberComparison : (b : S¹) → fiber R.realHopf b ≃ doubleCover b
fiberComparison b = compEquiv (R.fiberChart b) (pathToEquiv (family b))

comparisonTotal : S¹ ≃ Σ S¹ doubleCover
comparisonTotal = compEquiv (invEquiv R.totalEquiv)
  (Σ-cong-equiv-snd (λ b → pathToEquiv (family b)))

overBase : (z : S¹) → fst (equivFun comparisonTotal z) ≡ R.realHopf z
overBase z = refl
