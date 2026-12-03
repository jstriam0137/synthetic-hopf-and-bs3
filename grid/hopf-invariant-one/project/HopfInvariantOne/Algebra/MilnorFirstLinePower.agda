{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorFirstLinePower where

-- Uniform, unconditional degree-one classification in every internal
-- degree 2^m of the actual normalized Milnor cobar complex. The
-- isomorphism sends 1 to the cohomology class of Frobenius^m ξ₁.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MilnorProjection as P
import HopfInvariantOne.Algebra.MilnorCoassociativity as Powers
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayFirstLinePower as E₁
import HopfInvariantOne.Algebra.MilnorFirstLineClassification as Theorem

module Construction (m : ℕ) where
  private
    d = P.twoPower m
    page = May.InDegree.Associated.FirstPagePositive
    above : (p : ℕ) → isContr (page d (suc (suc p)) 0 .fst)
    above p = subst (λ e → isContr (page e (suc (suc p)) 0 .fst)) (sym (Powers.twoPower-agrees m))
      (E₁.Construction.above m p)
    line : AbGroupEquiv AC.Scalars (page d 1 0)
    line = subst (λ e → AbGroupEquiv AC.Scalars (page e 1 0)) (sym (Powers.twoPower-agrees m))
      (E₁.Construction.survives m)
    module Complete = Theorem.FromFirstPage.Use m above line
  equivalence : AbGroupEquiv AC.Scalars (BG.CohomologyPositive d 0)
  equivalence = Complete.equivalence
  generator : equivalence .fst .fst true ≡ H.class m
  generator = Complete.sends-one-to-h
  zero-element : equivalence .fst .fst false ≡ H.H.Hg.0g m
  zero-element = Complete.sends-zero-to-zero
