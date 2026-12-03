{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashHomotopyPairing where

-- Ordinary smash-induced bilinear pairings, including the universal
-- pairing and its output naturality. These have no extra suspension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-idfun)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.LoopPointwiseHomotopy as Pw
import HopfInvariantOne.Geometry.LoopMappingPairing as P
import HopfInvariantOne.Geometry.LoopMappingPairingNaturality as N
import HopfInvariantOne.Geometry.SuspendedPairingNaturality as SN
import HopfInvariantOne.Serre.LoopPairingNaturality as One

private variable ℓ : Level

module Smash {ℓ : Level} {A B C : Pointed ℓ} (p n : ℕ) (μ : A ⋀∙ B →∙ C) =
  P.Curried p n (One.curry μ)

natural : {A A' B B' C C' : Pointed ℓ}
  (f : A →∙ A') (g : B →∙ B') (h : C →∙ C')
  (μ : A ⋀∙ B →∙ C) (ν : A' ⋀∙ B' →∙ C')
  → h ∘∙ μ ≡ ν ∘∙ (f ⋀→∙ g)
  → (p n : ℕ) (x : πAb p A .fst) (y : πAb n B .fst)
  → πAbMap ((2 + p) + n) h .fst (Smash.pairing p n μ x y)
    ≡ Smash.pairing p n ν (πAbMap p f .fst x) (πAbMap n g .fst y)
natural f g h μ ν square = N.Construction.pair-natural f g h
  (One.curry μ) (One.curry ν)
  (sym (One.curry-post h μ) ∙ cong One.curry square ∙ SN.curry-both f g ν)

module Universal (A B : Pointed ℓ) (p n : ℕ) where
  Source = A ⋀∙ B
  degree = (2 + p) + n

  universal : πAb p A .fst → πAb n B .fst → πAb degree Source .fst
  universal = Smash.pairing p n (idfun∙ Source)

  evaluates : {C : Pointed ℓ} (μ : Source →∙ C) (x : πAb p A .fst) (y : πAb n B .fst)
    → πAbMap degree μ .fst (universal x y) ≡ Smash.pairing p n μ x y
  evaluates μ x y = natural (idfun∙ A) (idfun∙ B) μ (idfun∙ Source) μ
    (cong (μ ∘∙_) (sym ⋀→∙-idfun)) p n x y
    ∙ cong₂ (Smash.pairing p n μ) (Pw.map-identity-point p A x) (Pw.map-identity-point n B y)

  pairing-additive : {C : Pointed ℓ} (μ ν : Source →∙ Ω C)
    (x : πAb p A .fst) (y : πAb n B .fst)
    → Smash.pairing p n (Pw.pointwise-product μ ν) x y
      ≡ AbGroupStr._+_ (πAb degree (Ω C) .snd)
        (Smash.pairing p n μ x y) (Smash.pairing p n ν x y)
  pairing-additive {C = C} μ ν x y = sym (evaluates (Pw.pointwise-product μ ν) x y)
    ∙ Pw.pointwise-product-homotopy degree μ ν (universal x y)
    ∙ cong₂ (AbGroupStr._+_ (πAb degree (Ω C) .snd)) (evaluates μ x y) (evaluates ν x y)
