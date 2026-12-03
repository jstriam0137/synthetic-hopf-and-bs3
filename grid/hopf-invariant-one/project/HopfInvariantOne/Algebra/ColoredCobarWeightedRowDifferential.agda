{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarWeightedRowDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
import HopfInvariantOne.Algebra.ColoredCobarWeightedRowChart as Row
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m k t : ℕ)
  (d : ℕ → Bool) (exact : ∀ r → d (suc r) ≡ (r ≡ᵇ k)) where
  module I = Row.At A weight combine preserves V twice m k t d exact using (row; full; module F; module R; module I)
  open I public using (row)
  abstract
    formula : (x : I.F.Coeff) (p : Subset m (suc (suc k))) (w : I.I.T.Index (suc k)) → I.R.M.read (I.R.O.dC .fst (x .fst)) (suc k , p , w .fst)
      ≡ I.R.M.I.S.sumFin (suc (suc k)) (λ i → I.R.M.I.face i (I.I.T.extend (row .fst .fst x (Ord.drop-vertex p i))) (w .fst))
    formula x p w = I.R.M.matrix (x .fst) p (w .fst) ∙ I.R.M.I.S.sum-cong (suc (suc k)) _ _ (λ i →
      cong (λ h → I.R.M.I.face i h (w .fst)) (funExt (λ ts → sym (I.full x (Ord.drop-vertex p i) ts))))
