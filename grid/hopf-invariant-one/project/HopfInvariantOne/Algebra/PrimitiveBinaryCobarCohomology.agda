{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryCobarCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarBarFaces as Faces
import HopfInvariantOne.Algebra.ExteriorBarBasis as Count
import HopfInvariantOne.Algebra.ExteriorBarDualCohomology as Basis
import HopfInvariantOne.Comparison.Homology as HC

import HopfInvariantOne.Algebra.PrimitiveBinaryCobarComplex as Complex

module CountData (n : ℕ) where
  module V = Count.Construction.V n using (Index; count; representative)
  module W = Count.Construction.W n using (Word)
  module At (q : ℕ) = Count.Construction.At n q using (basis)

module At (n : ℕ) where
  open Complex.At n public
  open F.Level using (coordinates; Vector)
  module Cohomology (q : ℕ) where
    module V = HC.Construction (complex q)
    private
      j = suc (suc q)
      injective : isInjective (forward j)
      injective = isMono→isInjective (forward j)
        (λ {x} {y} p → sym (retEq (coordinates j .fst) x) ∙ cong (backward j .fst) p ∙ retEq (coordinates j .fst) y)
    module Transfer = Basis.Transfer {S = H.complex q} {T = complex q} (chain q)
      (coordinates (suc q) .fst .snd) (isEquiv→isSurjection (coordinates q .fst .snd)) injective

    count-basis : AbGroupEquiv (H.At.BasisGroup q) V.Homology
    count-basis = compGroupEquiv (H.At.equivalence q) Transfer.equivalence

    module Counts = CountData n
    module Map = HC.Induced {source = H.complex q} {target = complex q} (chain q)
    atomicCycle : B.W.Word (suc q) → V.Cycles .fst
    atomicCycle w = Map.onCycles (B.At.basis (suc q) (B.W.factors (suc q) w) .fst true , B.atomic-closed (suc q) w)
    on-basis : (a : Counts.V.Index (suc q)) → count-basis .fst .fst (Counts.At.basis q a .fst true)
      ≡ V.class (atomicCycle (Counts.V.representative (suc q) a .fst))
    on-basis a = cong (Transfer.equivalence .fst .fst) (H.At.on-basis q a)
      ∙ Transfer.on-class (B.At.basis (suc q) (B.W.factors (suc q) w) .fst true , B.atomic-closed (suc q) w)
      where
      w : B.W.Word (suc q)
      w = Counts.V.representative (suc q) a .fst
