{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.OpaquePullbackConstants where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Hopf.Cochains.SectionPullback
import Hopf.Cochains.PullbackConstants as Original

private
  variable
    ℓA ℓL ℓR ℓB ℓX : Level

abstract
  glueConstants :
    {A : Type ℓA} {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
    {X : Type ℓX}
    (al : A → L) (ar : A → R) (lb : L → B) (rb : R → B)
    (h : (a : A) → lb (al a) ≡ rb (ar a))
    (pb : IsPullback {lb = lb} {rb = rb} al ar h)
    (cA : X → A) (cL : X → L) (cR : X → R) (cB : X → B)
    (alConstant : (x : X) → al (cA x) ≡ cL x)
    (rbConstant : (x : X) → rb (cR x) ≡ cB x)
    → isEquiv cL → isEquiv cR → isEquiv cB → isEquiv cA
  glueConstants al ar lb rb h pb cA cL cR cB alConstant rbConstant eL eR eB =
    Original.glueConstants al ar lb rb h pb cA cL cR cB alConstant rbConstant eL eR eB
