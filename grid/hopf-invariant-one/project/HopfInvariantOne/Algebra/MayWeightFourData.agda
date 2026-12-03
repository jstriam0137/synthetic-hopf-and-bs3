{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayWeightFourData where

-- Literal weight-four representatives of genuine E₂ classes, including
-- their difference. A nonzero leading class excludes a primitive in
-- F₅, which is the low end of the bounded descent argument.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MilnorBigraded as BG
open import Cubical.Data.Nat.Base using (ℕ)

import HopfInvariantOne.Algebra.MayTargetRepresentatives as R

module Construction (d : ℕ) where
  private
    module F = May.InDegree.Filtration d using (Filtered)
    module A = May.InDegree.Associated d using (Gr; module Quotient)
    module H = May.InDegree.Associated.Cohomology d 4 3 using (Cycles; Homology; class; classHom; module Zg; module Hg)
    module Q = E₂.InDegree.Page d 3 2 using (Cycles; Homology; class; classHom; module Zg; module Hg)
  module Representative = R.Data (F.Filtered 4 4 .fst) (A.Gr 4 4 .fst) (H.Cycles .fst)
    (H.Homology .fst) (Q.Cycles .fst) (Q.Homology .fst)
    (A.Quotient.class 4 4) fst H.class fst Q.class
  open Representative public
