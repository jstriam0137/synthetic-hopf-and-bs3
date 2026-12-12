{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ThirdJamesCharacteristicCover where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-contractFstIso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north; toSusp)
import Cubical.HITs.Join as J
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import ThirdJamesBoundary using (module Stage; module Two)
open import JamesTransitionPushoutFibre using (module Transition)
import JamesRimPrimaryLift as Public
import ThirdJamesFiniteNull as Finite
open import Cubical.Homotopy.Group.LES using (module π'LES)

private
  a = S₊∙ 2
  c₁ : Stage.𝕁 1
  c₁ = north I.∷ I.[]
  c₂ = fst Two.C≃J₂ (pt Public.stage)

  coord₁ : Iso (fiber (I.incl {X∙ = a} {n = 0}) c₁) (north ≡ north)
  coord₁ = compIso (Σ-contractFstIso (I.[] , retEq Stage.𝕁₀≃Unit)) (congIso (equivToIso Stage.𝕁₁≃X))

  first = Iso.inv coord₁ ∘ toSusp (S₊∙ 1)
  first-connected : isConnectedFun 2 first
  first-connected = isConnectedComp _ _ _
    (isEquiv→isConnected _ (isoToIsEquiv (invIso coord₁)) _)
    (isConnectedσ 0 (sphereConnected 1))

  -- Joining two covers adds the connectivity of the unchanged factor.
  -- The middle symmetry lets the same unary theorem act on the other side.
  module Product {A B : Type₀} (k : ℕ) (v : A → B)
    (hv : isConnectedFun k v) (hb : isConnected k B) where
    private
      L = Path (S₊ 2) north north
      swap : {A B : Type₀} → J.join A B → J.join B A
      swap = J.join-commFun
      swap-connected : {A B : Type₀} (d : ℕ) → isConnectedFun d (swap {A} {B})
      swap-connected d = isEquiv→isConnected _ (isoToIsEquiv J.join-comm) d
      first-map = J.join→ v (idfun (S₊ 1))
      second-map = J.join→ (toSusp (S₊∙ 1)) (idfun B)
    cover : J.join A (S₊ 1) → J.join B L
    cover = swap ∘ second-map ∘ swap ∘ first-map
    connected : isConnectedFun (2 + k) cover
    connected = isConnectedComp _ _ _ (swap-connected _)
      (isConnectedComp _ _ _ (joinConnected 2 k (isConnectedσ 0 (sphereConnected 1)) hb)
        (isConnectedComp _ _ _ (swap-connected _) (subst (λ d → isConnectedFun d first-map) (+-comm k 2)
          (joinConnected k 2 hv (sphereConnected 1)))))

  module T₂ = Transition 0 north c₁
  module J₂ = Product 2 first first-connected (Stage.isConnectedIncl 2 (sphereConnected 2) 0 c₁)

  c₂-compare : north I.∷ c₁ ≡ c₂
  c₂-compare = sym (I.unit c₁) ∙ sym
    (cong (invEq Stage.𝕁₂≃P[X×X←X⋁X→X] ∘ fst Two.M≃J₂push) (retEq Two.M≃C (P.inr north))
     ∙ retEq Stage.𝕁₂≃P[X×X←X⋁X→X] (I.incl c₁))

  move₂ = substEquiv (fiber (I.incl {X∙ = a} {n = 1})) c₂-compare
  second = fst move₂ ∘ T₂.fill-transition ∘ invEq T₂.face-equivalence ∘ J₂.cover
    ∘ Iso.inv (IsoSphereJoin 1 1)
  second-connected : isConnectedFun 4 second
  second-connected = isConnectedComp _ _ _ (isEquiv→isConnected _ (snd move₂) _)
    (isConnectedComp _ _ _ (isConnectedFunSubtr 4 1 _ T₂.fill-connected)
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (snd (invEquiv T₂.face-equivalence)) _)
        (isConnectedComp _ _ _ J₂.connected (isEquiv→isConnected _ (isoToIsEquiv (invIso (IsoSphereJoin 1 1))) _))))

  module T₃ = Transition 1 north c₂
  module J₃ = Product 4 second second-connected (Stage.isConnectedIncl 2 (sphereConnected 2) 1 c₂)
  move₃ = substEquiv (fiber (I.incl {X∙ = a} {n = 2})) (sym (I.unit c₂))
  raw = fst move₃ ∘ T₃.fill-transition ∘ invEq T₃.face-equivalence ∘ J₃.cover
    ∘ Iso.inv (IsoSphereJoin 3 1)
  raw-connected : isConnectedFun 6 raw
  raw-connected = isConnectedComp _ _ _ (isEquiv→isConnected _ (snd move₃) _)
    (isConnectedComp _ _ _ (isConnectedFunSubtr 6 1 _ T₃.fill-connected)
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (snd (invEquiv T₃.face-equivalence)) _)
        (isConnectedComp _ _ _ J₃.connected (isEquiv→isConnected _ (isoToIsEquiv (invIso (IsoSphereJoin 3 1))) _))))

module LES = π'LES Finite.include

private
  chart : typ LES.fib ≃ fiber (I.incl {X∙ = a} {n = 2}) (I.incl c₂)
  chart = Σ-cong-equiv-fst Two.C≃J₂

cover : S₊ 5 → typ LES.fib
cover = invEq chart ∘ raw

cover-connected : isConnectedFun 6 cover
cover-connected = isConnectedComp _ _ _ (isEquiv→isConnected _ (snd (invEquiv chart)) _) raw-connected

fibre-connected : isConnected 6 (typ LES.fib)
fibre-connected = isConnectedRetractFromIso 6 (equivToIso chart) (Stage.isConnectedIncl 2 (sphereConnected 2) 2 _)
