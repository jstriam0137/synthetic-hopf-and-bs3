{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupRaisedSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1; EM→ΩEM+1-hom)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (raise; lift-map)
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Cup
import HopfInvariantOne.Geometry.FiniteExternalCupLoopSum as L
import HopfInvariantOne.Serre.EMCupLoop as Mapping

module Tower (A : ℕ → Pointed₀) (up : (p : ℕ) → A p →∙ Ω (A (suc p))) (op : typ (A 0) → typ (A 0) → typ (A 0))
  (first : (x y : typ (A 0)) → up 0 .fst (op x y) ≡ up 0 .fst x ∙ up 0 .fst y) where
  raised = raise A up
  add : (k : ℕ) (x y : typ (A 0)) → raised (suc k) .fst (op x y) ≡
    L.multiply k (A (suc k)) (raised (suc k) .fst x) (raised (suc k) .fst y)
  add zero x y = first x y
  add (suc k) x y = cong (lift-map (suc k) (up (suc k)) .fst) (add k x y)
    ∙ L.preserves k (up (suc k)) (raised (suc k) .fst x) (raised (suc k) .fst y)
  sum : (n : ℕ) → (F.Fin n → typ (A 0)) → typ (A 0)
  sum zero f = pt (A 0)
  sum (suc n) f = op (f F.zero) (sum n (λ i → f (F.suc i)))
  folds : (k n : ℕ) (f : F.Fin n → typ (A 0)) →
    raised (suc k) .fst (sum n f) ≡ L.Fold.total k (A (suc k)) n (λ i → raised (suc k) .fst (f i))
  folds k zero f = raised (suc k) .snd
  folds k (suc n) f = add k (f F.zero) (sum n (λ i → f (F.suc i)))
    ∙ cong (L.multiply k (A (suc k)) (raised (suc k) .fst (f F.zero))) (folds k n (λ i → f (F.suc i)))

module At (Y : Type₀) (R : Ring ℓ-zero) (q : ℕ) where
  G = Ring→AbGroup R
  module M = Mapping.Construction Y R using (Mapping; delooping)
  op : typ (M.Mapping q) → typ (M.Mapping q) → typ (M.Mapping q)
  op = Cup.Sum.plus Y G q
  first : (x y : typ (M.Mapping q)) → M.delooping q .fst (op x y) ≡ M.delooping q .fst x ∙ M.delooping q .fst y
  first x y j i z = (EM→ΩEM+1-hom q (x z) (y z) ∙ sym (cong-∙ (λ f → f z) (M.delooping q .fst x) (M.delooping q .fst y))) j i
  module Folds = Tower (λ p → M.Mapping (p + q)) (λ p → M.delooping (p + q)) op first
