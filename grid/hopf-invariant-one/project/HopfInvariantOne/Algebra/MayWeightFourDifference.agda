{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayWeightFourDifference where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Data.Nat.Base using (ℕ)
import HopfInvariantOne.Algebra.MayWeightFourData as Data
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MayLeadingDifference as D

module Construction (d : ℕ) where
  private
    module F = May.InDegree.Filtration d using (Filtered)
    module A = May.InDegree.Associated d using (Gr; module Quotient)
    module H = May.InDegree.Associated.Cohomology d 4 3 using (Cycles; Homology; class; classHom; module Zg; module Hg)
    module Q = E₂.InDegree.Page d 3 2 using (Cycles; Homology; class; classHom; module Zg; module Hg)
    module Z = AbGroupStr (F.Filtered 4 4 .snd)
  open Data.Construction d
  difference : Target → Target → Target
  difference a b .cochain = cochain a Z.- cochain b
  difference a b .top = H.Zg._-_ (top a) (top b)
  difference a b .represents = cong₂ (A.Quotient.Qg._-_ 4 4) (represents a) (represents b)
    ∙ sym (D.map-minus {A = F.Filtered 4 4} {B = A.Gr 4 4} (A.Quotient.classHom 4 4) (cochain a) (cochain b))
  difference a b .cycle = Q.Zg._-_ (cycle a) (cycle b)
  difference a b .leads = cong₂ H.Hg._-_ (leads a) (leads b) ∙ sym (D.map-minus {A = H.Cycles} {B = H.Homology} H.classHom (top a) (top b))
  value-difference : (a b : Target) → value (difference a b) ≡ Q.Hg._-_ (value a) (value b)
  value-difference a b = D.map-minus {A = Q.Cycles} {B = Q.Homology} Q.classHom (cycle a) (cycle b)
