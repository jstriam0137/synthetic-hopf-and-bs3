{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarMergedSlotValue where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; isProp≤)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.Data.List as L
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.AdmissibleWords as Deg
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Eval
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Alg
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Raw
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.PositiveBarMergeCoefficient as Merge
import HopfInvariantOne.Geometry.RepresentedOperationCategory as Rep

private
  A : ℕ → Type₀
  A d = Alg.Operations d .fst
  same : (F : ℕ → Type₀) {j : ℕ} {x y : F j} → Path (Σ ℕ F) (j , x) (j , y) → x ≡ y
  same F {j} {x} p = sym (substRefl {B = F} x) ∙ cong (λ q → subst F q x) (isSetℕ j j refl (cong fst p)) ∙ fromPathP (λ i → p i .snd)
  rep : ∀ k d → d < suc k → A d → Rep.Hom (suc k) (suc k + d)
  rep k d b = Stable.InWindow.equivalence k d b .fst .fst
  resize : ∀ k i {j} (p : i ≡ j) (v : A i) (ok : j < suc k) →
    Path (Σ ℕ (Rep.Hom (suc k))) (suc k + i , rep k i (subst (_< suc k) (sym p) ok) v)
      (suc k + j , rep k j ok (subst A p v))
  resize k i {j} p = J (λ j p → (v : A i) (ok : j < suc k) →
    Path (Σ ℕ (Rep.Hom (suc k))) (suc k + i , rep k i (subst (_< suc k) (sym p) ok) v)
      (suc k + j , rep k j ok (subst A p v)))
    base p
    where
    tag : Rep.Hom (suc k) (suc k + i) → Σ ℕ (Rep.Hom (suc k))
    tag x = suc k + i , x
    base : (v : A i) (ok : i < suc k) → Path (Σ ℕ (Rep.Hom (suc k)))
      (tag (rep k i (subst (_< suc k) refl ok) v)) (tag (rep k i ok (subst A refl v)))
    base v ok = cong tag (cong (λ b → rep k i b v) (isProp≤ (subst (_< suc k) refl ok) ok)
      ∙ cong (rep k i ok) (sym (substRefl {B = A} v)))

module At (slot : Bar.Slot) (d e : ℕ) (total : d + e ≡ suc (Bar.Slot.d slot)) where
  private
    k = Bar.Slot.k slot
    u = suc (Bar.Slot.d slot)
    w = Bar.Slot.window slot
    module M = Merge.At k d e (subst (_< suc k) (sym total) w) using (coefficient; represents)
    module S = Stable.InWindow k u w using (equivalence)
    module W = Raw.One slot using (axis; represents)
  coefficient : BasisWord e → BasisWord d → A u
  coefficient a b = subst A total (M.coefficient a b)
  abstract
    identifies : (a : BasisWord e) (b : BasisWord d) (weight : Deg.degree (a .fst L.++ b .fst) ≡ u) →
      W.axis (a .fst L.++ b .fst , weight) ≡ S.equivalence .fst .fst (coefficient a b)
    identifies a b weight = same (Rep.Hom (suc k)) (W.represents (a .fst L.++ b .fst , weight) ∙ sym (M.represents a b)
      ∙ resize k (d + e) total (M.coefficient a b) w)
