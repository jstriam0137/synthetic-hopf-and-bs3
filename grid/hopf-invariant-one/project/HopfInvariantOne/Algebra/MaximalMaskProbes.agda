{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MaximalMaskProbes where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Algebra.AbGroup.Base
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Block
import HopfInvariantOne.Algebra.MaximalTensorSynthesis as Matrix

module At (n : ℕ) (Idx : Type₀) (order : isFinOrd Idx) (mask : Idx → Mask n)
  (reflects : ∀ a b → mask a ≡ mask b → a ≡ b) (H : AbGroup ℓ-zero) (v : Idx → H .fst) where
  module B = Block.At n using (length; module Pair; module Diagonal)
  length : Idx → ℕ
  length i = B.length (mask i)
  module A = Matrix.At Idx order length H using (module C; module From)
  record Probes : Type₀ where
    field
      observe : Idx → AbGroupHom H Scalars
      blocks : (a b : Idx) → B.Pair.Reads (mask a) (mask b)
      expansion : (a b : Idx) → length a ≤ length b →
        observe b .fst (v a) ≡ B.Pair.From.coefficient (mask a) (mask b) (blocks a b)
  module From (p : Probes) (synthesis : AbGroupHom A.C.S.Total H)
    (basis : ∀ i → synthesis .fst (A.C.S.basis i .fst true) ≡ v i) where
    open Probes p
    private
      on : ∀ b → observe b .fst (v b) ≡ true
      on b = expansion b b ≤-refl ∙ B.Diagonal.on (mask b) (blocks b b)
      off : ∀ b a → length a ≤ length b → (a ≡ b → E.⊥) → observe b .fst (v a) ≡ false
      off b a small ne = expansion a b small ∙ B.Pair.From.off (mask a) (mask b) (blocks a b) small
        (λ same → ne (reflects a b same))
    open A.From v synthesis basis observe on off public using (independent)
