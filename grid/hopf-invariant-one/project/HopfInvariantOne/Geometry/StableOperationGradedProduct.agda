{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableOperationGradedProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; GroupEquiv→GroupHom; compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.TensorF2Bases as T
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as C
import HopfInvariantOne.Geometry.GradedOperationMultiplication as M
import HopfInvariantOne.Geometry.RepresentedOperationCategory as Op

Operations : ℕ → AbGroup ℓ-zero
Operations = C.At.Free

module At (d e : ℕ) where
  module G = M.At d e
  module Tensors = T.Construction (BasisWord e) (BasisWord d) (Operations e) (Operations d) idGroupEquiv idGroupEquiv
  outer = Operations e
  inner = Operations d
  product : AbGroupHom (outer ⨂ inner) (Operations (d + e))
  product = compGroupHom (GroupEquiv→GroupHom Tensors.equivalence) G.multiplication
  compose : outer .fst → inner .fst → Operations (d + e) .fst
  compose b a = product .fst (b ⊗ a)

  module Realization (k : ℕ) (win : d + e < suc k) where
    module K = G.Realization k win
    module D = K.K.D
    module B = D.T.B
    outer-rep = B.O.equivalence .fst .fst
    inner-rep = B.I.equivalence .fst .fst
    output-rep = K.K.E.R.B.equivalence .fst .fst
    private
      tensor : ∀ b a → D.T.Chart.equivalence .fst .fst (outer-rep b ⊗ inner-rep a) ≡ Tensors.equivalence .fst .fst (b ⊗ a)
      tensor b a = cong (Tensors.equivalence .fst .fst) (cong₂ (_⊗_ {AGr = outer} {BGr = inner}) (retEq (B.O.equivalence .fst) b) (retEq (B.I.equivalence .fst) a))
      realize : ∀ b a → invEq (D.T.Chart.equivalence .fst) (Tensors.equivalence .fst .fst (b ⊗ a)) ≡ (outer-rep b ⊗ inner-rep a)
      realize b a = cong (invEq (D.T.Chart.equivalence .fst)) (sym (tensor b a)) ∙ retEq (D.T.Chart.equivalence .fst) _
    correct : ∀ b a → output-rep (compose b a) ≡ subst K.K.O.C.H K.K.agree-degree (Op.compose (outer-rep b) (inner-rep a))
    correct b a = K.correct (Tensors.equivalence .fst .fst (b ⊗ a)) ∙ cong (λ v → subst K.K.O.C.H K.K.agree-degree (B.composition .fst v)) (realize b a)
