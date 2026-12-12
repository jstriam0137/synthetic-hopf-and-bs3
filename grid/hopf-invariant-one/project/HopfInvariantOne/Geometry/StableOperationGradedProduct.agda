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
import HopfInvariantOne.Algebra.TensorF2Bases as Tensor
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Change
import HopfInvariantOne.Geometry.GradedOperationMultiplication as M
import HopfInvariantOne.Geometry.RepresentedOperationCategory as Op

Operations : ℕ → AbGroup ℓ-zero
Operations = Change.At.Free

module At (d e : ℕ) where
  module G where
    open M.At d e public using (multiplication)
    module Window (k : ℕ) (win : d + e < suc k) = M.At.Window d e k win using (small; next)
  module Tensors = Tensor.Construction (BasisWord e) (BasisWord d) (Operations e) (Operations d) idGroupEquiv idGroupEquiv
  outer = Operations e
  inner = Operations d
  product : AbGroupHom (outer ⨂ inner) (Operations (d + e))
  product = compGroupHom (GroupEquiv→GroupHom Tensors.equivalence) G.multiplication
  compose : outer .fst → inner .fst → Operations (d + e) .fst
  compose b a = product .fst (b ⊗ a)

  module Realization (k : ℕ) (win : d + e < suc k) where
    module K where
      open M.At.Realization d e k win public using (correct)
      module K where
        open M.At.Window d e k win public using (small; next; agree-degree)
        module E where
          module R where
            module B = M.At.Window.E.R.B d e k win using (equivalence)
        module O where
          module C = M.At.Window.O.C d e k win using (H)
    module D where
      module T where
        module Chart = M.At.Window.D.T.Chart d e k win using (equivalence)
    module B where
      open M.At.Window.D.T.B d e k win public using (composition)
      module O = M.At.Window.D.T.B.O d e k win using (equivalence)
      module I = M.At.Window.D.T.B.I d e k win using (equivalence)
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
