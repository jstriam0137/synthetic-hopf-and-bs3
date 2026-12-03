{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableOperationCartanCoproduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Bool using (_and_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinOrd→isFinSet)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorSingleSlotProductIndex as M
import HopfInvariantOne.Algebra.FiniteDualTensorCoordinates as Tensor
import HopfInvariantOne.Geometry.StableProjectiveMilnorDual as Finite
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Milnor
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

private
  finite : (d : ℕ) → isFinSet (M.Index d)
  finite d = isFinOrd→isFinSet (Finite.InWindow.order d d ≤-refl)
module At (i j : ℕ) where
  private
    module T = Tensor.At.From (M.Index i) (M.Index j) (finite i) (finite j)
      (Op.Operations i) (Op.Operations j) (Milnor.At.canonical i) (Milnor.At.canonical j) using (chart; on-pure)
  TensorOperations = Op.Operations i ⨂ Op.Operations j
  Coordinates = ΠAbGroup {X = M.Index i × M.Index j} (λ _ → Scalars)
  chart : AbGroupEquiv TensorOperations Coordinates
  chart = T.chart
  private
    dual-product : AbGroupHom (Milnor.At.Coordinates (i + j)) Coordinates
    dual-product .fst read (r , s) = read (M.At.product r s)
    dual-product .snd = makeIsGroupHom λ a b → refl
  coproduct : AbGroupHom (Op.Operations (i + j)) TensorOperations
  coproduct = compGroupHom (GroupEquiv→GroupHom (Milnor.At.canonical (i + j)))
    (compGroupHom dual-product (GroupEquiv→GroupHom (invGroupEquiv chart)))
  on-monomials : (a : Op.Operations (i + j) .fst) (r : M.Index i) (s : M.Index j) →
    chart .fst .fst (coproduct .fst a) (r , s) ≡ Milnor.At.canonical (i + j) .fst .fst a (M.At.product r s)
  on-monomials a r s = funExt⁻ (secEq (chart .fst) _) (r , s)
  on-pure : (a : Op.Operations i .fst) (b : Op.Operations j .fst) (r : M.Index i) (s : M.Index j) →
    chart .fst .fst (a ⊗ b) (r , s) ≡ (Milnor.At.canonical i .fst .fst a r and Milnor.At.canonical j .fst .fst b s)
  on-pure = T.on-pure
