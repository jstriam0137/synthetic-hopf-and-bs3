{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSmashPairNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps

module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) where
  private
    U = A ⋀∙ C
    V = B ⋀∙ D
    h = f ⋀→∙ g
  module In (p q : ℕ) where
    private
      module S = Mixed.At p q A C
      module T = Mixed.At p q B D
      module P = Pair.Universal A C p q
      s = p + (2 + q)
      module Ev = E.Evaluation ℤ/2 s
    natural : (x : πAb p A .fst) (y : πAb q C .fst) →
      πAbMap s h .fst (S.loop-product x y) ≡ T.loop-product (πAbMap p f .fst x) (πAbMap q g .fst y)
    natural x y = sym (substCommSlice (λ n → πAb n U .fst) (λ n → πAb n V .fst)
      (λ n → πAbMap n h .fst) S.degree (P.universal x y)) ∙ cong (subst (λ n → πAb n V .fst) T.degree)
        (Pair.natural f g h (idfun∙ U) (idfun∙ V) (∘∙-idˡ h ∙ sym (∘∙-idʳ h)) p q x y)
    reads : (z : coHomRed (2 + s) ℤ/2 V) (x : πAb p A .fst) (y : πAb q C .fst) →
      Ev.evaluate (coHomFun∙ (2 + s) h z) .fst (S.loop-product x y) ≡
      Ev.evaluate z .fst (T.loop-product (πAbMap p f .fst x) (πAbMap q g .fst y))
    reads z x y = cong (λ j → j .fst (S.loop-product x y)) (Ev.evaluate-natural h z)
      ∙ cong (Ev.evaluate z .fst) (natural x y)
  module Pull (R : AbGroup ℓ-zero) (d : ℕ) where
    private
      module H = Exact.Functor R d
      l = f ⋀→∙ idfun∙ D
      r = idfun∙ A ⋀→∙ g
      l' = f ⋀→∙ idfun∙ C
      r' = idfun∙ B ⋀→∙ g
    left-first : (z : coHomRed d R V) → coHomFun∙ d r (coHomFun∙ d l z) ≡ coHomFun∙ d h z
    left-first z = H.compose r l z ∙ cong (λ j → coHomFun∙ d j z)
      (sym (⋀→∙-comp (idfun∙ A) f g (idfun∙ D)) ∙ cong₂ _⋀→∙_ (∘∙-idˡ f) (∘∙-idʳ g))
    right-first : (z : coHomRed d R V) → coHomFun∙ d l' (coHomFun∙ d r' z) ≡ coHomFun∙ d h z
    right-first z = H.compose l' r' z ∙ cong (λ j → coHomFun∙ d j z)
      (sym (⋀→∙-comp f (idfun∙ B) (idfun∙ C) g) ∙ cong₂ _⋀→∙_ (∘∙-idʳ f) (∘∙-idˡ g))

module Spheres (p q : ℕ) {B D : Pointed₀} (a : Reps.At.A {ℓ-zero} p →∙ B) (b : Reps.At.A {ℓ-zero} q →∙ D) where
  private
    module S (k : ℕ) = Reps.At {ℓ-zero} k
    unit : (k : ℕ) → πAb k (S.A k) .fst
    unit k = S.cl k (idfun∙ (S.A k))
    on-unit : (k : ℕ) {X : Pointed₀} (u : S.A k →∙ X) → πAbMap k u .fst (unit k) ≡ S.cl k u
    on-unit k u = S.natural k u (idfun∙ (S.A k)) ∙ cong (S.cl k) (∘∙-idˡ u)
    s = p + (2 + q)
    module M = Mixed.At p q B D
    module T = Mixed.At p q (S.A p) (S.A q)
    module Ev = E.Evaluation ℤ/2 s
  abstract
    agrees : (z z′ : coHomRed (2 + s) ℤ/2 (B ⋀∙ D)) →
      coHomFun∙ (2 + s) (a ⋀→∙ b) z ≡ coHomFun∙ (2 + s) (a ⋀→∙ b) z′ →
      Ev.evaluate z .fst (M.loop-product (S.cl p a) (S.cl q b)) ≡
      Ev.evaluate z′ .fst (M.loop-product (S.cl p a) (S.cl q b))
    agrees z z′ e = sym (on z) ∙ cong (λ u → Ev.evaluate u .fst (T.loop-product (unit p) (unit q))) e ∙ on z′
      where
      on : (u : coHomRed (2 + s) ℤ/2 (B ⋀∙ D)) → Ev.evaluate (coHomFun∙ (2 + s) (a ⋀→∙ b) u) .fst
        (T.loop-product (unit p) (unit q)) ≡ Ev.evaluate u .fst (M.loop-product (S.cl p a) (S.cl q b))
      on u = At.In.reads a b p q u (unit p) (unit q)
        ∙ cong (Ev.evaluate u .fst) (cong₂ M.loop-product (on-unit p a) (on-unit q b))
