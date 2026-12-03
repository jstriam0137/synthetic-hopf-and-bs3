{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarMatrixModel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.FiniteCochainMatrixModel as Data
import HopfInvariantOne.Algebra.ColoredCobarIndexedFaces as Faces
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as Weight
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord
import HopfInvariantOne.Comparison.Homology as H

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m s t : ℕ) where
  private
    module Co = Weight.At A weight V t using (Rows; extend)
    module F = Faces.At A ℕ combine V twice using (module S; face)
  matrix : ∀ k → Co.Rows m k .fst → Co.Rows m (suc k) .fst
  matrix k x p w = F.S.sumFin (suc (suc k)) (λ i → F.face i (Co.extend (x (Ord.drop-vertex p i))) (w .fst))
  open Data.At (Co.Rows m s) (Co.Rows m (suc s)) (Co.Rows m (suc (suc s))) (matrix s) (matrix (suc s)) public using (Model; pack; compare)
