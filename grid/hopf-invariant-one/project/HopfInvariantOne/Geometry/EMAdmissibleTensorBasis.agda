{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleTensorBasis where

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
import HopfInvariantOne.Geometry.EMSquarefreeSlotBasis as SlotBasis
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

module At (k D : ℕ) where
  module X = Reads.At k D using (module P; module T; module K; module F; module I; module From)
  module P = X.P
  module T = X.T
  module K = X.K
  module W (t : ℕ) = Slots.At T.T.A (λ a → P.wt (a .fst)) Scalars t
  module From (prior : P.Previous) where
    module H = X.From prior
    module A = H.A
    module Basis (s t : ℕ) (le : t ≤ D) where
      module C = H.On s t le
      module J = C.Q
      module Fd = Finite.At P.H.H.weights s t
      chart : AbGroupEquiv (coHomGr t ℤ/2 (P.B.P.Loops s)) (W.Coeff t s)
      chart = A.chart s t le
      index : W.Index t s → X.F.Row s t
      index = Iso.fun (J.index s)
      module Sd = SlotBasis.At P.H.H.weights s t using (entry; extended)
      module Direct = Fd.C.S
      -- The cell below is the actual pullback to loop tuples.
      representative : W.Index t s → coHom t ℤ/2 (P.B.P.Loops s)
      representative = λ w → C.cell (index w)
      on : (v w : W.Index t s) → chart .fst .fst (representative v) w ≡ T.δ (index v .fst) (w .fst)
      on v w = sym (C.Read.Dg.matches w (representative v)) ∙ cong (C.L.Read.read Scalars (C.Read.Dg.graded w)) (C.realization (index v)) ∙ C.Read.reads w (index v .fst)
      full : (v : W.Index t s) (us : V.Vec (Slot T.T.A) s) → W.extend t (chart .fst .fst (representative v)) us ≡ T.δ (index v .fst) us
      full v = Sd.extended v (chart .fst .fst (representative v)) (on v)
      comparison : AbGroupEquiv Direct.Total (coHomGr t ℤ/2 (P.B.P.Loops s))
      comparison = compGroupEquiv Fd.coordinates (invGroupEquiv chart)
      generator : (v : W.Index t s) → comparison .fst .fst (Direct.basis v .fst true) ≡ representative v
      generator v = cong (invEq (chart .fst)) (funExt coeff) ∙ retEq (chart .fst) (representative v)
        where
        coeff : (w : W.Index t s) → Fd.coordinates .fst .fst (Direct.basis v .fst true) w ≡ chart .fst .fst (representative v) w
        coeff w = Sd.entry v w ∙ sym (on v w)
