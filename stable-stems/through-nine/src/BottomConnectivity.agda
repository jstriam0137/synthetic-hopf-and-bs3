{-# OPTIONS --safe --cubical --guardedness #-}
module BottomConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

module Fibre (h : Ω (S₊∙ 3) →∙ Ω (S₊∙ 5)) where
  projection : isConnectedFun 4 (λ (a : typ (π'LES.fib h)) → fst a)
  projection x = isConnectedRetractFromIso 4
    (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
    (isConnectedPath 4 (isConnectedPath 5 (sphereConnected 5) _ _) _ _)

  connected : isConnected 3 (typ (π'LES.fib h))
  connected = connectedFunPresConnected 3 {f = fst}
    (isConnectedPath 3 (sphereConnected 3) _ _) (isConnectedFunSubtr 3 1 _ projection)

module On (h : Ω (S₊∙ 3) →∙ Ω (S₊∙ 5)) (j : S₊∙ 2 →∙ π'LES.fib h)
          (triangle : (x : S₊ 2) → fst (fst j x) ≡ fst (toSuspPointed (S₊∙ 2)) x) where
  G = π'LES.fib j

  connected : isConnected 3 (typ G)
  connected = isConnectedFunCancel' (fst j) fst 3 (Fibre.projection h)
    (subst (isConnectedFun 3) (sym (funExt triangle))
      (isConnectedFunSubtr 3 1 _ (isConnectedσ 1 {A = S₊∙ 2} (sphereConnected 2))))
    (pt (π'LES.fib h))
