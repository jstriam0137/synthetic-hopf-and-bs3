{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarWords where

-- Literal tensors of squarefree monomials are exactly the generators
-- of the already checked free-module bar presentation. Both directions
-- are identified, including the external coefficient in the free module.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.TensorProduct
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.TensorF2BasisComputation as TensorBasis
import HopfInvariantOne.Algebra.TensorFreeBasis as TensorFree
import HopfInvariantOne.Algebra.BarTensorComplex as Bar
import HopfInvariantOne.Algebra.ExteriorBarPresentation as Presentation

module Construction (n : ℕ) where
  module P = Presentation.Construction n
  module B = Bar.Construction P.R P.K (E.two-zero n)
  private
    module C (q : ℕ) = Selection.Construction (P.Word q) (λ _ → AC.Scalars)

  tensor : (q : ℕ) → P.Word q → B.Object q .fst
  tensor zero tt = true
  tensor (suc q) (m , w) = Squarefree.monomial n m ⊗ tensor q w

  coefficients-word : (q : ℕ) (w : P.Word q)
    → P.coefficients q .fst .fst (tensor q w) ≡ C.basis q w .fst true
  coefficients-word zero tt = refl
  coefficients-word (suc q) (m , w) = TensorBasis.Construction.on-pure
    (Squarefree.Mask n) (P.Word q) (E.Coefficient n) (B.Group q)
    (Squarefree.equivalence n) (P.coefficients q)
    (Squarefree.monomial n m) (tensor q w) m w
    (Squarefree.encode-basis n m true) (coefficients-word q w)

  word : (q : ℕ) → P.R .fst → P.Word q → B.Object (suc q) .fst
  word q r w = r ⊗ tensor q w

  toFree-word : (q : ℕ) (r : P.R .fst) (w : P.Word q)
    → P.bar-to-free q .fst .fst (word q r w) ≡ P.Free.inclusion q w .fst r
  toFree-word q r w = cong (TensorFree.Construction.forward P.R (P.Word q) (E.two-zero n) .fst)
    (cong (λ x → r ⊗ x) (coefficients-word q w))
    ∙ TensorFree.Construction.forward-basis P.R (P.Word q) (E.two-zero n) r w

  fromFree-basis : (q : ℕ) (r : P.R .fst) (w : P.Word q)
    → P.free-to-bar q .fst .fst (P.Free.inclusion q w .fst r) ≡ word q r w
  fromFree-basis q r w = cong (invEq (P.bar-to-free q .fst)) (sym (toFree-word q r w))
    ∙ retEq (P.bar-to-free q .fst) (word q r w)
