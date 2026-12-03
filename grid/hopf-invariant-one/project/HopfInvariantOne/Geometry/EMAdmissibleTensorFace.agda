{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleTensorFace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomFun)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot)
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as Slots
import HopfInvariantOne.Algebra.SquarefreeSlotFinite as Finite
import HopfInvariantOne.Geometry.EMAdmissibleTensorReads as Reads
import HopfInvariantOne.Geometry.EMAdmissibleJoinFace as Faces
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

import HopfInvariantOne.Geometry.EMAdmissibleTensorBasis as Bases

module At (k D : ℕ) where
  module Base = Bases.At k D using (module P; module T; module W; module From)
  module P = Base.P
  module T = Base.T
  module W = Base.W
  module From (prior : P.Previous) where
    module Basis = Base.From.Basis prior
    module Step (s t : ℕ) (le : t ≤ D) where
      module L = Basis s t le
      module U = Basis (suc s) t le
      module Fce = Faces.At k D s
      axis : (i : F.Fin (suc (suc s))) (v : W.Index t s) (u : W.Index t (suc s)) →
        U.chart .fst .fst (coHomFun t (P.B.P.face i) (L.representative v)) u ≡ T.I.face i (W.extend t (L.chart .fst .fst (L.representative v))) (u .fst)
      axis i v u = sym (U.C.Read.Dg.matches u _) ∙ cong (λ a → U.C.L.Read.read Scalars ρ (U.C.L.pull (P.B.P.face i) a)) (L.C.realization (L.index v))
        ∙ Fce.coefficient ρ (u .fst) (U.C.Read.reads u) i (L.index v .fst) ∙ cong (λ g → T.I.face i g (u .fst)) (sym (funExt (L.full v)))
        where ρ = U.C.Read.Dg.graded u
