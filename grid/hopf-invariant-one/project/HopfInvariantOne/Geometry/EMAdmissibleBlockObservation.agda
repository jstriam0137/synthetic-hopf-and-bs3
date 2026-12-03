{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleBlockObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Block
import HopfInvariantOne.Algebra.SquarefreeBlockRoutes as Routes
import HopfInvariantOne.Geometry.ProjectiveMaskBlockEvaluation as Eval
import HopfInvariantOne.Geometry.EMAdmissiblePrimitiveCoordinates as Prims
import HopfInvariantOne.Geometry.ProjectiveBlockProducts as Blocks
import HopfInvariantOne.Geometry.ProjectiveBlockTensorFunctional as Tensor
import HopfInvariantOne.Geometry.TaggedExternalRead as Read

module At (k D : ℕ) where
  module P = Prims.At k D using (module W; projective; X; B)
  l = P.W.Fd.count
  module B = Block.At l using (order; Slot)
  module Row (target : Mask l) where
    b = B.order target .fst
    e : F.Fin b ≃ B.Slot target
    e = compEquiv FinData≃SumFin (invEquiv (B.order target .snd))
    module R = Routes.With b using (Route; fold)
    module V = Eval.At k D b using (module M; module C; block; evaluation)
    slot : F.Fin b → Read.Read P.X
    slot i = P.projective (e .fst i .fst)
    private
      ρ = Tensor.At.tensor k b slot
    observe : (t : ℕ) → AbGroupHom (coHomGr t ℤ/2 P.B) Scalars
    observe t = compGroupHom (V.C.Iu.pull b t) (ρ t)
    value : (a : Mask l) → R.Route a → F.Fin b → F.Fin l → Bool
    value a r i h = Read.read P.X (P.projective h) (V.block a r i)
    term : (a : Mask l) → R.Route a → Bool
    term a r = Blocks.allFinite b (λ i → value a r i (e .fst i .fst))
    abstract
      computes : (t : ℕ) (a : V.M.P.C.Slice t) → observe t .fst (V.M.P.value t a) ≡ R.fold (a .fst) Scalars (term (a .fst))
      computes t a = V.evaluation ρ t a ∙ cong (R.fold (a .fst) Scalars)
        (funExt λ r → Tensor.At.evaluates k b slot (V.block (a .fst) r))
