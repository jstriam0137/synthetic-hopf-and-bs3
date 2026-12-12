{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.SphereThomSqFour where

-- A sphere-family theorem kept independent of the concrete grid. Its
-- specialization below uses the actual inverse-total projection.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed using (typ; _→∙_)
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Nat.Properties using (injSuc; snotz)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Relation.Nullary using (¬_)
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH; SqH-top)
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW

private
  different : ¬ (3 ≡ 6)
  different p = snotz (injSuc (injSuc (injSuc (sym p))))

module Family (P : S₊ 4 → Type₀) (chart : P north ≃ S₊ 3)
  (total : Σ (S₊ 4) P ≃ S₊ 7) where
  projection : S₊ 7 → S₊ 4
  projection x = fst (invEq total x)
  private
    C = cofib∙ projection
    abstract
      classes : Thom.Classes 4 (typ C)
      classes = Thom.SphereFamily.classes 2 6 different north P chart total
    module M = Thom.Classes classes using (lower; upper; cup-square; upper-nonzero)
    lower : coHom 4 ℤ/2 (typ C)
    lower = M.lower .fst .fst fone
    detected : ¬ (SqH 4 4 ≤-refl lower ≡ 0ₕ 8)
    detected z = M.upper-nonzero (sym (SqH-top 4 ≤-refl lower ∙ M.cup-square) ∙ z)
  abstract
    witness : SqW.Witness C 4 4 ≤-refl
    witness = Iter.unreduced C 3 4 ≤-refl lower detected

module WithWitness (h : S₊∙ 7 →∙ S₊∙ 4) (witness : SqW.Witness (cofib∙ (h .fst)) 4 4 ≤-refl) where
  module S = Iter.SphereMap 6 3 (h .fst)
  module D = S.Square 4 4 ≤-refl witness using (bound; persists)
  f : S₊∙ 23 →∙ S₊∙ 20
  f = S.pointed 15

  abstract
    suspended-witness : SqW.Witness (cofib∙ (f .fst)) 20 4 (D.bound 16)
    suspended-witness = D.persists 16
