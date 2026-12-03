{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedReducedOperationEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; +-assoc)
open import Cubical.Data.Nat.Order using (_<_; isProp≤)
open import Cubical.Data.Sigma using (Σ-syntax; ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.StableOperationGradedProduct as A
import HopfInvariantOne.Geometry.StableReducedOperationAction as Op
import HopfInvariantOne.Geometry.StableReducedOperationComposition as Compose

module On (X : Pointed₀) where
  H = λ (i : ℕ) → coHomRed (suc i) ℤ/2 X
  Total = Σ ℕ H
  tag : (k : ℕ) → H k → Total
  tag k x = k , x
  operation : ℕ → Type₀
  operation d = A.Operations d .fst
  apply : ∀ k d → d < suc k → operation d → H k → Total
  apply k d b θ x = (k + d) , Op.At.On.action k d b θ X .fst x
  cast : ∀ {i j} (p : i ≡ j) (x : H i) → Path Total (i , x) (j , subst H p x)
  cast p x = ΣPathP (p , subst-filler H p x)
  extract : {j : ℕ} {u v : H j} → Path Total (j , u) (j , v) → u ≡ v
  extract {j} {u} {v} p = subst (λ q → PathP (λ i → H (q i)) u v) (isSetℕ j j (cong fst p) refl) (λ i → p i .snd)
  arguments : {x y : Total} (p : x ≡ y) (e : ℕ) (b : e < suc (x .fst)) (c : e < suc (y .fst)) (θ : operation e) →
    apply (x .fst) e b θ (x .snd) ≡ apply (y .fst) e c θ (y .snd)
  arguments {x = x} = J (λ y p → (e : ℕ) (b : e < suc (x .fst)) (c : e < suc (y .fst)) (θ : operation e) →
    apply (x .fst) e b θ (x .snd) ≡ apply (y .fst) e c θ (y .snd))
    (λ e b c θ → cong (λ v → apply (x .fst) e v θ (x .snd)) (isProp≤ b c))
  coefficients : ∀ {d e} (p : d ≡ e) (k : ℕ) (b : d < suc k) (c : e < suc k) (θ : operation d) (x : H k) →
    apply k d b θ x ≡ apply k e c (subst operation p θ) x
  coefficients {d} = J (λ e p → (k : ℕ) (b : d < suc k) (c : e < suc k) (θ : operation d) (x : H k) →
    apply k d b θ x ≡ apply k e c (subst operation p θ) x)
    (λ k b c θ x → cong₂ (λ w v → apply k d w v x) (isProp≤ b c) (sym (substRefl {B = operation} θ)))
  composite : (k f e : ℕ) (all : f + e < suc k) (lo : f < suc k) (hi : e < suc (k + f))
    (β : operation f) (θ : operation e) (x : H k) →
    apply (k + f) e hi θ (Op.At.On.action k f lo β X .fst x) ≡ apply k (f + e) all (A.At.compose f e θ β) x
  composite k f e all lo hi β θ x =
    cong₂ (λ b c → apply (k + f) e c θ (Op.At.On.action k f b β X .fst x)) (isProp≤ lo W.small) (isProp≤ hi W.next)
    ∙ cast (sym (+-assoc k f e)) actual ∙ cong (tag (k + (f + e))) (Compose.At.By.compose k f e all β θ X x)
    where
    module W = A.At.G.Window f e k all using (small; next)
    actual : H ((k + f) + e)
    actual = Op.At.On.action (k + f) e W.next θ X .fst (Op.At.On.action k f W.small β X .fst x)
