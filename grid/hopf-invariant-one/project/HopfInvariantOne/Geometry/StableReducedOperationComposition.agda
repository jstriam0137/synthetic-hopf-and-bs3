{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableReducedOperationComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed)
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableOperationGradedProduct as A
import HopfInvariantOne.Geometry.RepresentedOperationCategory as Rep

import HopfInvariantOne.Geometry.RepresentedCohomologyOperations as Op

module At (k r e : ℕ) (stable : r + e < suc k) where
  private
    module R = A.At.Realization r e k stable using (outer-rep; inner-rep; output-rep; correct; module K)
    module W = R.K.K using (small; next; agree-degree)
    q = sym (+-assoc k r e)
    ordinary : ℕ → Type₀ → Type₀
    ordinary l X = coHom l ℤ/2 X
    apply : (d : ℕ) (X : Type₀) → ordinary (suc k) X → Rep.Hom (suc k) d → ordinary d X
    apply d X c f = Op.At.realize (suc k) d f .fst X c
    cast-action : {u v : ℕ} (p : u ≡ v) (X : Type₀) (c : ordinary (suc k) X)
      (f : Rep.Hom (suc k) u) →
      subst (λ d → ordinary d X) p (apply u X c f) ≡ apply v X c (subst (Rep.Hom (suc k)) p f)
    cast-action {u} p X c f = J (λ v p → subst (λ d → ordinary d X) p (apply u X c f) ≡ apply v X c (subst (Rep.Hom (suc k)) p f))
      (substRefl _ ∙ sym (cong (apply u X c) (substRefl f))) p
  module By (a : A.Operations r .fst) (b : A.Operations e .fst) (X : Pointed₀) where
    private
      module I = Act.At k r W.small a using (module On; ordinary)
      module O = Act.At (k + r) e W.next b using (module On; ordinary)
      module T = Act.At k (r + e) stable (A.At.compose r e b a) using (module On)
      module S (d : ℕ) = Act.Positive d X using (reduce; forget; reflect)
      cast-forget : {i j : ℕ} (p : i ≡ j) (z : coHomRed (suc i) ℤ/2 X) →
        S.forget j (subst (λ d → coHomRed (suc d) ℤ/2 X) p z) ≡ subst (λ d → ordinary (suc d) (typ X)) p (S.forget i z)
      cast-forget {i} p z = J (λ j p → S.forget j (subst (λ d → coHomRed (suc d) ℤ/2 X) p z)
        ≡ subst (λ d → ordinary (suc d) (typ X)) p (S.forget i z)) (cong (S.forget i) (substRefl z) ∙ sym (substRefl _)) p
    abstract
      compose : (x : coHomRed (suc k) ℤ/2 X) →
        subst (λ d → coHomRed (suc d) ℤ/2 X) q (O.On.action X .fst (I.On.action X .fst x))
        ≡ T.On.action X .fst x
      compose x = S.reflect (k + (r + e)) _ _ (cast-forget q _
        ∙ cong (subst (λ d → ordinary (suc d) (typ X)) q)
          (O.On.computes X _ ∙ cong (O.ordinary .fst (typ X)) (I.On.computes X x) ∙ sym (Rep.natural
            {n = suc k} {m = suc (k + r)} {t = suc ((k + r) + e)} (R.inner-rep a) (R.outer-rep b) (typ X) c))
        ∙ cast-action (cong suc q) (typ X) c fg
        ∙ cong (λ v → Op.At.realize (suc k) (suc k + (r + e)) v .fst (typ X) c)
          (cong (λ p → subst (Rep.Hom (suc k)) p fg) (isSetℕ _ _ (cong suc q) W.agree-degree) ∙ sym (R.correct b a))
        ∙ sym (T.On.computes X x))
        where
        c : ordinary (suc k) (typ X)
        c = S.forget k x
        fg : Rep.Hom (suc k) (suc ((k + r) + e))
        fg = Rep.compose {n = suc k} {m = suc (k + r)} {t = suc ((k + r) + e)} (R.outer-rep b) (R.inner-rep a)
