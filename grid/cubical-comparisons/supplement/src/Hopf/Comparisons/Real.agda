{-# OPTIONS --safe --cubical #-}
module Hopf.Comparisons.Real where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not; _⊕_)
import Hopf.Spheres.Real as R
import Hopf.Homotopy.RealSign as Sign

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
