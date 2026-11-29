{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.PullbackConstants where

-- Constants descend through a specified homotopy pullback.  All
-- naturality equations are supplied as paths between the actual maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Data.Sigma
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.TerminalField using (reverseFiberContr)

private
  variable
    ℓA ℓL ℓR ℓB ℓX : Level

pullbackProjectionEquiv :
  {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (lb : L → B) (rb : R → B)
  → isEquiv rb → Pullback lb rb ≃ L
pullbackProjectionEquiv lb rb eq =
  Σ-contractSnd (λ l → reverseFiberContr rb eq (lb l))

pullbackTopEquiv :
  {A : Type ℓA} {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (al : A → L) (ar : A → R) (lb : L → B) (rb : R → B)
  (h : (a : A) → lb (al a) ≡ rb (ar a))
  → IsPullback {lb = lb} {rb = rb} al ar h
  → isEquiv rb → isEquiv al
pullbackTopEquiv al ar lb rb h pb eq =
  snd (compEquiv (pullbackMap {lb = lb} {rb = rb} al ar h , pb)
    (pullbackProjectionEquiv lb rb eq))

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
  isEquiv[equivFunA≃B∘f]→isEquiv[f]
    cA (al , pullbackTopEquiv al ar lb rb h pb rbEquiv)
    (subst isEquiv (sym (funExt alConstant)) eL)
  where
  rbEquiv : isEquiv rb
  rbEquiv = isEquiv[f∘equivFunA≃B]→isEquiv[f]
    rb (cR , eR) (subst isEquiv (sym (funExt rbConstant)) eB)
