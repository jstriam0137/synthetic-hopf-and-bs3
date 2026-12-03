{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductWangReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; _and_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⊗_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
import HopfInvariantOne.Algebra.MilnorBigraded as Milnor
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedActualBarCup as Axes
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NormalizedBarAxisTail as Head
import HopfInvariantOne.Geometry.NormalizedBarFrontReadout as Reader
import HopfInvariantOne.Geometry.NormalizedBarWordCut as Cuts
import HopfInvariantOne.Geometry.NormalizedFreeBarDiagonal as Free
import HopfInvariantOne.Geometry.WangNormalizedBarComponents as Wang
import HopfInvariantOne.Continuation.ProductCartan as Cartan
import HopfInvariantOne.Continuation.ProductPartition as P
import HopfInvariantOne.Continuation.ProductPositiveDiagonal as Positive

module At (range : G.Cutoffs) (i j : ℕ) where
  private
    d = i + j
    module B = Bar.In range using (B; free-leading; unit-leading)
    module W = Cuts.In range using (Cuts; start; module Advance; module Depth)
    module C = Cartan.In range using (Normal; normalize; module Words)
    module D = Wang.In range i j using (module Input; module Left; module Right)

  module Diagonal (p q : ℕ) (cut : W.Cuts p q) (α : Milnor.N i p .fst) (β : Milnor.N j q .fst) where
    private
      module Raw = Free.In.Component range p q cut i j using (diagonal)
      module Read = Reader.In.Read range p q i j α β using (read)
      module M = Axes.In.Pair range p q i j using (coefficient)
      form = M.coefficient (Cup.product i j p q α β .fst .fst)
    read : B.free-leading d (p + q) .fst → Bool
    read z = Read.read .fst (Raw.diagonal .fst z)
    reduced : B.B d (p + q) .fst → Bool
    reduced x = form .fst (C.normalize p q i j .fst (cut i j .fst x))
    factors : (z : B.free-leading d (p + q) .fst) → read z ≡ reduced (z .fst)
    factors z = cong (form .fst) (Positive.In.Component.factors range p q cut i j z)

  private
    module Computation (p q : ℕ) (prior : W.Cuts p q) (next : W.Cuts (suc p) q)
        (step : next i j ≡ W.Advance.hom p q prior i j)
        (α : Milnor.N i (suc p) .fst) (β : Milnor.N j q .fst) where
      module A = Diagonal (suc p) q next α β
      module X = Axes.In.At range (suc (p + q)) d using (I; axis)
      module S = C.Words p q prior i j using (module On)
      private
        form = Axes.In.Pair.coefficient range (suc p) q i j (Cup.product i j (suc p) q α β .fst .fst)
      on-word : (v : X.I) → A.read (B.unit-leading d (suc (p + q)) .fst (X.axis v))
        ≡ form .fst (P.Select.component (C.Normal (suc p) q i j) i
                 (Head.At.e range (p + q) d v) (S.On.Split.read v))
      on-word v = A.factors _ ∙ cong (form .fst)
        (cong (λ h → C.normalize (suc p) q i j .fst (h .fst (X.axis v))) step
        ∙ S.On.deconcatenate v)

  module First (q : ℕ) (α : Milnor.N i 1 .fst) (β : Milnor.N j q .fst) where
    private
      module A = Diagonal 1 q (W.Depth.first q) α β
      module X = Axes.In.At range (suc q) d using (I; axis)
      module M = Axes.In.Pair range 1 q i j using (coefficient; multiplicative)
      form = M.coefficient (Cup.product i j 1 q α β .fst .fst)
    module On (v : X.I) where
      private
        module F = Cartan.In.First range q i j v
        e = Head.At.e range q d v
        z = B.unit-leading d (suc q) .fst (X.axis v)
      off-degree : ¬ (e ≡ i) → A.read z ≡ false
      off-degree ne = A.factors z ∙ cong (form .fst) (F.off-degree ne) ∙ IsGroupHom.pres1 (form .snd)
      module Match (eq : e ≡ i) where
        private
          module Split = F.Match eq
          left = Axes.In.At.B.comparison range 1 i .fst .fst α
          right = Axes.In.At.B.comparison range q j .fst .fst β
        on-degree : A.read z ≡ (left .fst Split.head and right .fst Split.tail)
        on-degree = A.factors z ∙ cong (form .fst) Split.on-degree
          ∙ cong (λ h → h .fst (Split.head ⊗ Split.tail)) (M.multiplicative α β)

  module Input (α : Milnor.N i 1 .fst) (β : Milnor.N j 1 .fst) where
    module Words = First.On 1 α β using (off-degree; module Match)
    open Computation 0 1 (W.start 1) (W.Depth.first 1) (W.Depth.first-step 1 i j) α β public using (on-word)
    private module Row = Diagonal 1 1 (W.Depth.first 1) α β
    open Row public using (reduced)
    actual : (z : B.free-leading d 2 .fst) → Bool
    actual z = Reader.In.Read.read range 1 1 i j α β .fst (D.Input.diagonal .fst z)
    readback : (z : B.free-leading d 2 .fst) → actual z ≡ reduced (z .fst)
    readback = Row.factors

  module Left (α : Milnor.N i 3 .fst) (β : Milnor.N j 1 .fst) where
    open Computation 2 1 (W.Depth.second 1) (W.Depth.third 1) (W.Depth.third-step 1 i j) α β public using (on-word)
    private module Row = Diagonal 3 1 (W.Depth.third 1) α β
    open Row public using (reduced)
    actual : (z : B.free-leading d 4 .fst) → Bool
    actual z = Reader.In.Read.read range 3 1 i j α β .fst (D.Left.diagonal .fst z)
    readback : (z : B.free-leading d 4 .fst) → actual z ≡ reduced (z .fst)
    readback = Row.factors

  module Right (α : Milnor.N i 1 .fst) (β : Milnor.N j 3 .fst) where
    module Words = First.On 3 α β using (off-degree; module Match)
    open Computation 0 3 (W.start 3) (W.Depth.first 3) (W.Depth.first-step 3 i j) α β public using (on-word)
    private module Row = Diagonal 1 3 (W.Depth.first 3) α β
    open Row public using (reduced)
    actual : (z : B.free-leading d 4 .fst) → Bool
    actual z = Reader.In.Read.read range 1 3 i j α β .fst (D.Right.diagonal .fst z)
    readback : (z : B.free-leading d 4 .fst) → actual z ≡ reduced (z .fst)
    readback = Row.factors
