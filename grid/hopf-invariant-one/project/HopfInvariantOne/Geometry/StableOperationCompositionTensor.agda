{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableOperationCompositionTensor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.StableCohomologyPrimitives as Primitive
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Test
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as E

module At (k d e : ℕ) (small : d < suc k) (next : e < suc (k + d)) where
  n = suc k
  m = n + d
  t = m + e
  module I = Stable.InWindow k d small using (on-word; equivalence; module E; module B; module U)
  module O = Stable.InWindow (k + d) e next using (on-word; equivalence; module E; module B; module U)
  module U = E.Universal n using (Space; generator; module C)
  module T = Test.At.Test U.Space m using (pull; graded; on-generator)
  module P = Primitive.At (k + d) e next using (action)
  Inner = I.E.H
  Outer = O.E.H
  Result = coHomGr t ℤ/2 U.Space
  value : Outer .fst → Inner .fst → Result .fst
  value v u = T.pull u t .fst v
  composition : AbGroupHom (Outer ⨂ Inner) Result
  composition = ⨂→AbGroup-elim-hom Result (λ z → value (z .fst) (z .snd))
    (λ v x y → IsGroupHom.pres· (P.action U.Space v .snd) x y)
    (λ v w x → IsGroupHom.pres· (T.pull x t .snd) v w)
    (IsGroupHom.pres1 (P.action U.Space (AbGroupStr.0g (Outer .snd)) .snd))
  i-axis : BasisWord d → Inner .fst
  i-axis j = I.equivalence .fst .fst (I.B.B.basis j .fst true)
  o-axis : BasisWord e → Outer .fst
  o-axis i = O.equivalence .fst .fst (O.B.B.basis i .fst true)
  computes : ∀ i j → Path U.C.Class (t , composition .fst (o-axis i ⊗ i-axis j)) (U.C.homogeneous-word (i .fst) (U.generator (j .fst)))
  computes i j = cong (T.graded (i-axis j)) (O.on-word i) ∙ T.on-generator (i-axis j) (i .fst)
    ∙ cong (U.C.homogeneous-word (i .fst)) (I.on-word j)
