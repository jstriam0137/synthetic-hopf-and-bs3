{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereLoopSmashOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ; Ω^→≈post∘∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.LoopMappingTranspose as T
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
import HopfInvariantOne.Serre.LoopPairingNaturality as Curry

module Sphere (n : ℕ) where
  S = S₊∙ (2 + n)
  loop = Iso.fun (IsoSphereMapΩ (2 + n)) (idfun∙ S)
  fundamental = ST.∣ loop ∣₂
  computes : {Y : Pointed₀} (u : S →∙ Y)
    → Ω^→ (2 + n) u .fst loop ≡ Iso.fun (IsoSphereMapΩ (2 + n)) u
  computes {Y} u = sym (Iso.sec chart _)
    ∙ cong (Iso.fun chart) (sym (cong (λ h → h .fst loop) (Ω^→≈post∘∙ (suc n) u))
      ∙ cong (u ∘∙_) (Iso.ret (IsoSphereMapΩ (2 + n)) (idfun∙ S)) ∙ ∘∙-idˡ u)
    where chart = IsoSphereMapΩ {A = Y} (2 + n)

-- Testing the actual loop-defined smash pairing on the two sphere
-- identity classes is an equivalence for every pointed target.
module At (p q : ℕ) (C : Pointed₀) where
  private
    module P = Sphere p
    module Q = Sphere q
    m = 2 + p
    n = 2 + q
    X = P.S ⋀∙ Q.S
    s = Shift.iterated m q C .fst
    raw : (X →∙ C) ≃ typ ((Ω^ n) ((Ω^ m) C))
    raw = compEquiv (isoToEquiv (invIso (Smash.adjunctionIso P.S Q.S C)))
      (compEquiv (isoToEquiv (IsoSphereMapΩ m)) (compEquiv (T.equivalence m Q.S C .fst) (isoToEquiv (IsoSphereMapΩ n))))
    raw-test : (u : X →∙ C) → let t = Curry.curry u in
      Ω^→ n (T.Curried.lifted t m .fst P.loop) .fst Q.loop ≡ raw .fst u
    raw-test u = Q.computes (T.Curried.lifted (Curry.curry u) m .fst P.loop)
      ∙ cong (Iso.fun (IsoSphereMapΩ n)) (cong (T.transpose m Q.S C .fst) (P.computes (Curry.curry u)))
  chart : ST.∥ X →∙ C ∥₂ ≃ πAb (m + q) C .fst
  chart = compEquiv (isoToEquiv (ST.setTruncIso (equivToIso raw))) s
  abstract
    computes : (u : X →∙ C) → Pair.Smash.pairing p q u P.fundamental Q.fundamental ≡ chart .fst ST.∣ u ∣₂
    computes u = cong (s .fst) (cong ST.∣_∣₂ (raw-test u))
