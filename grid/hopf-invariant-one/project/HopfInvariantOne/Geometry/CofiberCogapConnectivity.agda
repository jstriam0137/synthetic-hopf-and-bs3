{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberCogapConnectivity where

-- The actual cofiber cogap and relative-to-cofiber map, with connectivity
-- proved by the pinned synthetic Blakers--Massey theorem.  Indices below
-- are the library's isConnected/isConnectedFun hlevels, stated literally.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
open import HopfInvariantOne.Geometry.FiberBaseChangeConnectivity

private
  variable
    ℓ : Level

module Cogap {A B : Pointed ℓ} (f : A →∙ B) where
  private
    module C = PointedArrow f

  quotient = C.quotient

  cogap : A →∙ fiber∙ quotient
  cogap .fst a = f .fst a , sym (push a)
  cogap .snd = ΣPathP (f .snd ,
    compPath-filler' (λ i → inr (f .snd (~ i))) (sym (push (pt A))))

  module QuotientFiber = FiberSequence quotient

  relative-into-fiber : fiber∙ f →∙ fiber∙ QuotientFiber.inclusion
  relative-into-fiber .fst (a , p) = cogap .fst a , p
  relative-into-fiber .snd i = cogap .snd i , (λ j → f .snd (i ∨ j))

  relative-loop : fiber∙ f →∙ Ω C.Cofiber
  relative-loop = ≃∙map QuotientFiber.canonical-fiber-equivalence ∘∙ relative-into-fiber

  relative-loop-value : (a : typ A) (p : f .fst a ≡ pt B)
    → relative-loop .fst (a , p)
      ≡ push a ∙ cong inr p ∙ quotient .snd
  relative-loop-value a p = refl

  module Connectivity (n m : ℕ)
    (connected-domain : isConnected (suc n) (typ A))
    (connected-map : isConnectedFun (suc m) (f .fst)) where

    private
      module BM = BlakersMassey□ (λ (_ : typ A) → tt) (f .fst) n m
        (isConnected→isConnectedFun (suc n) connected-domain) connected-map

      pullback-to-fiber : Iso (Σ (Unit × typ B) BM.PushoutPath×) (typ (fiber∙ quotient))
      Iso.fun pullback-to-fiber ((tt , b) , p) = b , sym p
      Iso.inv pullback-to-fiber (b , p) = (tt , b) , sym p
      Iso.sec pullback-to-fiber (b , p) = refl
      Iso.ret pullback-to-fiber ((tt , b) , p) = refl

    cogap-connected : isConnectedFun (n + m) (cogap .fst)
    cogap-connected = isConnectedComp (Iso.fun pullback-to-fiber) BM.toPullback (n + m)
      (isEquiv→isConnected _ (isoToIsEquiv pullback-to-fiber) (n + m))
      BM.isConnected-toPullback

    relative-into-fiber-connected : isConnectedFun (n + m) (relative-into-fiber .fst)
    relative-into-fiber-connected = BaseChange.fiber-connected
      (cogap .fst) (QuotientFiber.inclusion .fst) (n + m) cogap-connected (pt B)

    relative-loop-connected : isConnectedFun (n + m) (relative-loop .fst)
    relative-loop-connected = isConnectedComp
      (QuotientFiber.canonical-fiber-equivalence .fst .fst) (relative-into-fiber .fst) (n + m)
      (isEquiv→isConnected _ (QuotientFiber.canonical-fiber-equivalence .fst .snd) (n + m))
      relative-into-fiber-connected
