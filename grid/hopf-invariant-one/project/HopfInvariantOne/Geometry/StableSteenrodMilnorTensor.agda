{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableSteenrodMilnorTensor where

open import Cubical.Foundations.Prelude hiding (I; J)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (Bool; true)
import Cubical.Data.Vec as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; invGroupEquiv; GroupHom≡)
import HopfInvariantOne.Algebra.TensorBasisAgreement as Agreement
import HopfInvariantOne.Algebra.TensorF2Bases as Tensor
import HopfInvariantOne.Algebra.TensorF2BasisComputation as Compute
import HopfInvariantOne.Algebra.ScalarBasisRead as Scalar
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Geometry.StableOperationCompositionTensor as C
import HopfInvariantOne.Geometry.UniversalSteenrodMilnorComposition as Vals
import HopfInvariantOne.Geometry.ProjectiveMilnorCoproductPairing as P
import HopfInvariantOne.Geometry.ProjectiveMilnorTensorTests as Tests
import HopfInvariantOne.Geometry.ProjectiveVectorInput as Input
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as U
import HopfInvariantOne.Geometry.TaggedExternalRead as Read

module At (k d e : ℕ) (small : d < suc k) (next : e < suc (k + d)) where
  module B = C.At k d e small next using (n; m; t; Inner; Outer; Result; composition; i-axis; o-axis; computes; module I; module O; module U)
  I = BasisWord e
  J = BasisWord d
  Labels = I × J
  Pairs = B.Outer ⨂ B.Inner
  i-chart = invGroupEquiv B.I.equivalence
  o-chart = invGroupEquiv B.O.equivalence
  module Ax = Agreement.At.Bases I J B.Outer B.Inner B.O.equivalence B.I.equivalence using (agree; pair)
  module Compare = Compute.Construction I J B.Outer B.Inner o-chart i-chart using (on-pure)
  module Chart = Tensor.Construction I J B.Outer B.Inner o-chart i-chart using (Target; equivalence)
  module Pair (i : I) (j : J) = Vals.At.Words k (i .fst) (j .fst) using (module P; module Cut; degree-word; full-coproduct)
  slot-evaluation : Milnor.C² .fst → Labels → Bool
  slot-evaluation c (i , j) = Pair.P.E.Vn.coeff i j (Pair.degree-word i j) .fst (Pair.Cut.Tensor.hom i j .fst c)
  tensor-evaluation : Milnor.C² .fst → AbGroupHom Pairs Scalars
  tensor-evaluation c = compGroupHom (GroupEquiv→GroupHom Chart.equivalence) (Scalar.Construction.read Labels (slot-evaluation c))
  private
    basis-value : ∀ c i j → tensor-evaluation c .fst (Ax.pair i j) ≡ slot-evaluation c (i , j)
    basis-value c i j = cong (Scalar.Construction.read Labels (slot-evaluation c) .fst)
      (Compare.on-pure (B.o-axis i) (B.i-axis j) i j (retEq (B.O.equivalence .fst) _) (retEq (B.I.equivalence .fst) _))
      ∙ Scalar.Construction.on-basis Labels (slot-evaluation c) (i , j)

  module Monomial (hs : V.Vec ℕ B.n) where
    module T = U.At.Test (Input.At.X k) B.n using (coordinates)
    projective = T.coordinates (Input.At.class k) (Tests.test k hs)
    actual : AbGroupHom Pairs Scalars
    actual = compGroupHom B.composition (projective B.t)
    delta = Milnor.coproduct .fst (P.monomial hs)
    dual-coproduct : actual ≡ tensor-evaluation delta
    dual-coproduct = GroupHom≡ (funExt (Ax.agree Scalars actual (tensor-evaluation delta) pair))
      where
      pair : ∀ i j → actual .fst (Ax.pair i j) ≡ tensor-evaluation delta .fst (Ax.pair i j)
      pair i j = cong (Read.read B.U.Space projective) (B.computes i j) ∙ Pair.full-coproduct i j hs ∙ sym (basis-value delta i j)
