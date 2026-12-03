{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarNormalMatrixModel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
import HopfInvariantOne.Algebra.ColoredCobarNormalization as Norm
import HopfInvariantOne.Algebra.ColoredCobarBidegreeMatrix as Matrix
import HopfInvariantOne.Algebra.ColoredCobarMatrixModel as Common
import HopfInvariantOne.Comparison.Homology as H

module At (A : Type₀) (wt : A → ℕ) (table : A → A → List A)
  (preserves : ∀ a b → All (λ z → wt z ≡ wt a + wt b) (table a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  Assoc = Norm.At.Bar.E.PositiveAssociative A wt table preserves V twice
  module Window (assoc : Assoc) (m s t : ℕ) where
    private
      module M = Matrix.At.Window A wt table preserves V twice assoc m s t using (module Nrm; module Transport; normal-to-matrix)
      module S = H.ShortComplex M.Transport.complex
      module C = Common.At A wt table V twice m s t using (Model; pack)
    Normal : AbGroup ℓ-zero
    Normal = M.Nrm.HN.Homology
    model : C.Model Normal
    model = C.pack Normal M.Transport.complex (S.incoming .snd) (S.outgoing .snd) S.square-zero refl M.normal-to-matrix
