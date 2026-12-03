{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarCupEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Bool using (_and_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⊗_)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Leading
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.GradedActualBarCup as Pair

module In (range : Graded.Cutoffs) where
  module Term (n d : ℕ) where
    private module B = Leading.In range d using (B; free-leading)
    module F = Forms.At (B.B n) (B.B (suc n)) Scalars using (computes; equivalence)
    module E = Cobar.In.Term range d n using (chart; module C)
    -- Evaluation on any leading coefficient factors through its augmentation.
    evaluate : (x : BG.N d n .fst) (z : B.free-leading n .fst) →
      E.chart .fst .fst x .fst .fst z ≡ E.C.comparison .fst .fst x .fst (z .fst)
    evaluate x z = F.computes (E.chart .fst .fst x) (z .fst) (z .snd)
      ∙ cong (λ h → h .fst (z .fst)) (secEq (F.equivalence .fst) (E.C.comparison .fst .fst x))

  module Product (n m d e : ℕ) where
    private
      module L = Leading.In range d using (free-leading)
      module R = Leading.In range e using (free-leading)
      module P = Pair.In.Pair range n m d e using (coefficient; multiplicative)
      module X = Term n d using (module E; evaluate)
      module Y = Term m e using (module E; evaluate)
    -- The coefficient on the ordered bar factors is computed with the same
    -- normalized polynomial product as the Wang maps, including positive leading terms.
    on-leading : (x : BG.N d n .fst) (y : BG.N e m .fst)
      (u : L.free-leading n .fst) (v : R.free-leading m .fst) →
      P.coefficient (Cup.product d e n m x y .fst .fst) .fst (u .fst ⊗ v .fst)
      ≡ (X.E.chart .fst .fst x .fst .fst u and Y.E.chart .fst .fst y .fst .fst v)
    on-leading x y u v = cong (λ h → h .fst (u .fst ⊗ v .fst)) (P.multiplicative x y)
      ∙ sym (cong₂ _and_ (X.evaluate x u) (Y.evaluate y v))
