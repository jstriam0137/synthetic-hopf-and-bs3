{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeVerticalTensorEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp→isSet)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Serre.MixedFiberCores as Core
import HopfInvariantOne.Continuation.NativeVerticalTensorChart as Chart
import HopfInvariantOne.Continuation.NativeVerticalTensorPairing as Tensor

private
  Π H : Pointed₀ → ℕ → Type₀
  Π A k = πAb k A .fst
  H A k = coHomRed (2 + k) ℤ/2 A
  module V (k : ℕ) = E.Evaluation ℤ/2 k using (evaluate)
  Self : AbGroup ℓ-zero → Type₀
  Self G = (x : G .fst) → AbGroupStr.-_ (G .snd) x ≡ x
  minus : Self ℤ/2
  minus = ℤ/2-elim refl refl
  reflects : {A : AbGroup ℓ-zero} → AbGroupEquiv A ℤ/2 → Self A
  reflects {A} e x = sym (retEq (e .fst) (AbGroupStr.-_ (A .snd) x))
    ∙ cong (invEq (e .fst)) (IsGroupHom.presinv (e .snd) x ∙ minus _) ∙ retEq (e .fst) x
  K = EM∙ ℤ/2
  self : (n : ℕ) → Self (πAb n (K (2 + n)))
  self n = reflects (E.Coefficients.EM-homotopy-equivalence ℤ/2 n)
  regrade : (A : Pointed₀) {k a b : ℕ} (e : k ≡ a) (f : k ≡ b) (z : H A a) (x : Π A k) →
    V.evaluate a z .fst (subst (Π A) e x) ≡
    V.evaluate b (subst (H A) f (subst (H A) (sym e) z)) .fst (subst (Π A) f x)
  regrade A e f z x = (λ i → V.evaluate (e (~ i)) (subst-filler (H A) (sym e) z i) .fst
    (subst-filler (Π A) e x (~ i))) ∙ λ i → V.evaluate (f i)
      (subst-filler (H A) f (subst (H A) (sym e) z) i) .fst (subst-filler (Π A) f x i)

module At (X Y : Pointed₀) {B : Type₀} (g : typ Y → B) (p q : ℕ) where
  private
    module C = Chart.At X Y g
    module N = Core.Vertical X Y g
    W = X ⋀∙ C.G.Cofiber
    n = (2 + p) + q
    t = (2 + p) + suc q
    s = p + (3 + q)
    e = +-suc (2 + p) q
    module M = Mixed.At p (suc q) X C.G.Cofiber
    module U = Pair.Universal X C.G.Cofiber p (suc q)
    Z = K (3 + n)
    neg : Self (πAb t Z)
    neg = subst (λ d → Self (πAb t (K (2 + d)))) e (self t)
  tensor : H C.C.Cofiber (suc n) → H W s
  tensor u = subst (H W) M.degree (subst (H W) (sym e) (coHomFun∙ (3 + n) C.into u))
  module On (x : Π X p) (y : Π N.G q) where
    private
      r = D.relative-to-cofiber q C.arrow .fst y
      a = U.universal x r
      v = Pair.Smash.pairing p q N.core x y
      coeff = E.Coefficients.coefficient-hom ℤ/2 (suc n) .fst
      module T = Tensor.At X Y g {Z} (isHomogeneousEM (3 + n))
      on-rep : (u : C.C.Cofiber →∙ Z) → D.relative-evaluation n N.v ST.∣ u ∣₂ .fst v ≡
        V.evaluate s (tensor ST.∣ u ∣₂) .fst (M.loop-product x r)
      on-rep u = cong coeff (T.With.On.shifted u p q x y neg ∙ cong (subst (Π Z) e)
        (sym (U.evaluates w x r)) ∙ substCommSlice (Π W) (Π Z) (λ i → πAbMap i w .fst) e a)
        ∙ regrade W e M.degree ST.∣ w ∣₂ a
        where w = u ∘∙ C.into
    abstract
      evaluates : (u : H C.C.Cofiber (suc n)) → D.relative-evaluation n N.v u .fst v ≡
        V.evaluate s (tensor u) .fst (M.loop-product x r)
      evaluates = ST.elim (λ _ → isProp→isSet (AbGroupStr.is-set (ℤ/2 .snd) _ _)) on-rep
