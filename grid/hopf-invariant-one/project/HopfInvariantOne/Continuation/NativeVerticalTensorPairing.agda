{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeVerticalTensorPairing where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-identity-point)
open import HopfInvariantOne.Geometry.LoopShiftNaturality using (loop-shift-natural-point)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.LoopMappingPairing as P
import HopfInvariantOne.Geometry.LoopMappingPairingNaturality as Natural
import HopfInvariantOne.Geometry.SmashFactorNaturality as Pre
import HopfInvariantOne.Serre.LoopPairingNaturality as One
import HopfInvariantOne.Serre.TwoVariableLoopExchange as Exchange
import HopfInvariantOne.Serre.SecondInputPairingShift as Shift
import HopfInvariantOne.Serre.MixedFiberCores as Core
import HopfInvariantOne.Continuation.NativeVerticalTensorChart as Chart

module At (X Y : Pointed₀) {B : Type₀} (g : typ Y → B) {Z : Pointed₀} (hom : isHomogeneous Z) where
  private
    module V = Core.Vertical X Y g
    module C = Chart.At X Y g
    r = C.G.relative-loop
  module With (u : C.C.Cofiber →∙ Z) where
    private
      w = u ∘∙ C.into
      c = One.curry w
      rc = Exchange.second c
      k = Ω→ u ∘∙ C.C.relative-loop
      l = One.curry V.core
      h : (x : typ X) → u ∘∙ C.slice x ≡ c .fst x
      h x = →∙Homogeneous≡ hom (funExt λ _ → refl)
      point : (x : typ X) (y : typ V.G) →
        k .fst (V.core .fst (inr (x , y))) ≡ rc .fst x .fst (r .fst y)
      point x y = cong (Ω→ u .fst) (sym (C.loop x y))
        ∙ sym (Ω→∘ u (C.slice x) (r .fst y)) ∙ cong (λ j → Ω→ j .fst (r .fst y)) (h x)
      square : post∘∙ V.G k ∘∙ l ≡ Pre.precompose-map r (Ω Z) ∘∙ (rc ∘∙ idfun∙ X)
      square = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
        (funExt λ x → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (point x)))
      module N = Natural.Construction (idfun∙ X) r k l rc square

    module On (p q : ℕ) (x : πAb p X .fst) (y : πAb q V.G .fst) where
      private
        n = (2 + p) + q
        t = (2 + p) + suc q
        core = Pair.Smash.pairing p q V.core x y
        m = πAbMap q r .fst y
        step = homotopy-loop-shift-one n Z .fst .fst
        lower : πAbMap n (Ω→ u) .fst (πAbMap n C.C.relative-loop .fst core) ≡ P.Curried.pairing p q rc x m
        lower = sym (map-compose n (Ω→ u) C.C.relative-loop core)
          ∙ N.pair-natural p q x y ∙ cong (λ z → P.Curried.pairing p q rc z m) (map-identity-point p X x)
      abstract
        shifted : ((z : πAb t Z .fst) → AbGroupStr.-_ (πAb t Z .snd) z ≡ z) →
          πAbMap (suc n) u .fst (D.relative-to-cofiber n V.v .fst core) ≡
          subst (λ d → πAb d Z .fst) (+-suc (2 + p) q)
            (Pair.Smash.pairing p (suc q) w x (D.relative-to-cofiber q C.arrow .fst y))
        shifted self = sym (loop-shift-natural-point n u (πAbMap n C.C.relative-loop .fst core))
          ∙ cong step lower ∙ Shift.Construction.unsigned-shift c p q x m self
