{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBottomConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (congSuspIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J
open import Cubical.HITs.Wedge.Base using (fold⋁)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import StemSeven.JamesBottomLift using (stage; collapse; module J₂; module Q; bottom)

private
  K = J.join (S₊ 3) (S₊ 3)
  att : K → S₊ 4
  att = fold⋁ ∘ J₂.W
  terminal : {A : Type₀} → A → Unit
  terminal _ = tt
  switched = P.Pushout att terminal
  switch = P.symPushout terminal att
  embed : S₊ 4 → typ stage
  embed = P.inr
  embed' : S₊ 4 → switched
  embed' = P.inl
  B = P.cofib embed
  B' = P.cofib embed'

  reverse-inner : Iso B B'
  Iso.fun reverse-inner (P.inl tt) = P.inl tt
  Iso.fun reverse-inner (P.inr c) = P.inr (fst switch c)
  Iso.fun reverse-inner (P.push x i) = P.push x i
  Iso.inv reverse-inner (P.inl tt) = P.inl tt
  Iso.inv reverse-inner (P.inr c) = P.inr (invEq switch c)
  Iso.inv reverse-inner (P.push x i) = P.push x i
  Iso.sec reverse-inner (P.inl tt) = refl
  Iso.sec reverse-inner (P.inr c) = cong P.inr (Iso.sec (equivToIso switch) c)
  Iso.sec reverse-inner (P.push x i) = refl
  Iso.ret reverse-inner (P.inl tt) = refl
  Iso.ret reverse-inner (P.inr (P.inl tt)) = refl
  Iso.ret reverse-inner (P.inr (P.inr x)) = refl
  Iso.ret reverse-inner (P.inr (P.push j i)) = refl
  Iso.ret reverse-inner (P.push x i) = refl

  -- Pasting the two defining pushouts cancels the bottom S⁴, leaving
  -- the suspension of S³ * S³. Its map on the stage is our collapse.
  cofiber-iso : Iso B (S₊ 8)
  cofiber-iso = compIso reverse-inner (compIso (P.PushoutDistr.PushoutDistrIso terminal att terminal)
    (compIso P.PushoutSuspIsoSusp (congSuspIso (IsoSphereJoin 3 3))))

  collapse-law : (x : typ stage) → Iso.fun cofiber-iso (P.inr x) ≡ fst collapse x
  collapse-law (P.inl tt) = refl
  collapse-law (P.inr x) = refl
  collapse-law (P.push j i) = refl

  boundary-connected : isConnected 8 K
  boundary-connected = isConnectedRetractFromIso 8 (IsoSphereJoin 3 3) (sphereConnected 7)

  module BM = BlakersMassey□ terminal embed 4 7
    (isConnected→isConnectedFun 5 (sphereConnected 4))
    (inrConnected 8 terminal att (isConnected→isConnectedFun 8 boundary-connected))

  reverse-path : Iso (Σ (Unit × typ stage) BM.PushoutPath×)
    (Σ[ x ∈ typ stage ] Path B (P.inr x) (P.inl tt))
  Iso.fun reverse-path ((tt , x) , p) = x , sym p
  Iso.inv reverse-path (x , p) = (tt , x) , sym p
  Iso.sec reverse-path _ = refl
  Iso.ret reverse-path _ = refl

  compare : Σ (Unit × typ stage) BM.PushoutPath× ≃ typ Q.fib
  compare = compEquiv (isoToEquiv reverse-path)
    (Σ-cong-equiv-snd λ x → compEquiv (isoToEquiv (congIso cofiber-iso))
      (compPathlEquiv (sym (collapse-law x))))

  bottom-comparison : fst compare ∘ BM.toPullback ≡ fst bottom
  bottom-comparison i x = P.inr x , lUnit refl (~ i)

-- This gives surjectivity on π₁₀. A lift of a map out of S¹¹ requires
-- one more connectivity index than Blakers–Massey supplies here.
bottom-connected : isConnectedFun 11 (fst bottom)
bottom-connected = subst (isConnectedFun 11) bottom-comparison
  (isConnectedComp _ _ 11 (isEquiv→isConnected _ (snd compare) 11) BM.isConnected-toPullback)

-- The cofiber of the bottom S⁴ in J₂ is the top sphere S⁸; its
-- restriction to J₂ is exactly the collapse used to form Q.fib.
stage-base : S₊ 4 → typ stage
stage-base = embed

stage-quotient : Iso (P.cofib stage-base) (S₊ 8)
stage-quotient = cofiber-iso

stage-quotient-on-stage : (x : typ stage) → Iso.fun stage-quotient (P.inr x) ≡ fst collapse x
stage-quotient-on-stage = collapse-law
