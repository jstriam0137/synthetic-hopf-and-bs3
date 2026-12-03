{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualFreeBarHomCobar where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; invGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Free
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Dual
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.CoordinateComplexComparison as Change

module In (range : Graded.Cutoffs) (d : ℕ) where
  private module G = Free.In range d using (B; boundary; differential; on-unit; on-positive)
  module Term (n : ℕ) where
    module F = Forms.At (G.B n) (G.B (suc n)) Scalars using (Forms; equivalence; read)
    module C = Graded.In.At range n d using (comparison)
    chart = compGroupEquiv C.comparison (invGroupEquiv F.equivalence)
  module Step (n : ℕ) where
    private
      module X = Term n
      module Y = Term (suc n)
      module D = Forms.Step (G.B n) (G.B (suc n)) (G.B (suc (suc n))) Scalars (G.boundary n) (G.boundary (suc n))
        (G.differential n) (G.on-unit n) (G.on-positive n) using (differential; adjoint)
    open D public using (differential)
    commutes : ∀ z → Y.chart .fst .fst (BG.d d n .fst z) ≡ differential .fst (X.chart .fst .fst z)
    commutes z = cong (invEq (Y.F.equivalence .fst)) (Dual.At.dual-chain range n d z
      ∙ cong (compGroupHom (G.boundary n)) (sym (secEq (X.F.equivalence .fst) (X.C.comparison .fst .fst z)))
      ∙ sym (D.adjoint (X.chart .fst .fst z))) ∙ retEq (Y.F.equivalence .fst) _
  module Cohomology (n : ℕ) = Change.Conjugate (BG.complex d n) (Term.F.Forms n) (Term.F.Forms (suc n)) (Term.F.Forms (suc (suc n)))
    (Term.chart n) (Term.chart (suc n)) (Term.chart (suc (suc n))) (Step.differential n) (Step.differential (suc n))
    (Step.commutes n) (Step.commutes (suc n)) using (target; comparison; homology-equivalence)
