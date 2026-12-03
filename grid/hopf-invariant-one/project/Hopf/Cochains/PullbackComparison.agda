{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.PullbackComparison where

-- Equivalences of homotopy pullbacks retain both commuting paths.  The
-- relative theorem requires a path of complete cones, including their
-- matching path, instead of only equalities of their point projections.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Hopf.Cochains.SectionPullback

private
  variable
    ℓA ℓA' ℓL ℓL' ℓR ℓR' ℓB ℓB' : Level

pullbackEquiv :
  {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  {L' : Type ℓL'} {R' : Type ℓR'} {B' : Type ℓB'}
  (lb : L → B) (rb : R → B) (lb' : L' → B') (rb' : R' → B')
  (eL : L ≃ L') (eR : R ≃ R') (eB : B ≃ B')
  (left : (l : L) → equivFun eB (lb l) ≡ lb' (equivFun eL l))
  (right : (r : R) → equivFun eB (rb r) ≡ rb' (equivFun eR r))
  → Pullback lb rb ≃ Pullback lb' rb'
pullbackEquiv lb rb lb' rb' eL eR eB left right =
  Σ-cong-equiv eL λ l → Σ-cong-equiv eR λ r →
    compEquiv (congEquiv eB)
      (compEquiv (compPathlEquiv (sym (left l))) (compPathrEquiv (right r)))

relativePullback :
  {A : Type ℓA} {A' : Type ℓA'}
  {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  {L' : Type ℓL'} {R' : Type ℓR'} {B' : Type ℓB'}
  (al : A → L) (ar : A → R) (lb : L → B) (rb : R → B)
  (h : (a : A) → lb (al a) ≡ rb (ar a))
  (al' : A' → L') (ar' : A' → R') (lb' : L' → B') (rb' : R' → B')
  (h' : (a : A') → lb' (al' a) ≡ rb' (ar' a))
  (pb : IsPullback {lb = lb} {rb = rb} al ar h)
  (pb' : IsPullback {lb = lb'} {rb = rb'} al' ar' h')
  (comparison : Pullback lb rb ≃ Pullback lb' rb')
  (f : A → A')
  (conePath : (a : A) →
    equivFun comparison (pullbackMap {lb = lb} {rb = rb} al ar h a)
      ≡ pullbackMap {lb = lb'} {rb = rb'} al' ar' h' (f a))
  → isEquiv f
relativePullback al ar lb rb h al' ar' lb' rb' h' pb pb' comparison f conePath =
  isEquiv[equivFunA≃B∘f]→isEquiv[f] f
    (pullbackMap {lb = lb'} {rb = rb'} al' ar' h' , pb')
    (subst isEquiv (funExt conePath)
      (snd (compEquiv (pullbackMap {lb = lb} {rb = rb} al ar h , pb) comparison)))
