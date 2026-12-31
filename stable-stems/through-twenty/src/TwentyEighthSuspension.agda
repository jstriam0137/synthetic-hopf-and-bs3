{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyEighthSuspension where

-- In the integral charts E₇ includes the cyclic summand and E₈ projects
-- onto it. This computes both suspensions on every residue, with the
-- same choice of order-eight lift on all three spheres.

open import Cubical.Foundations.Prelude

private module OddJamesCommutatorDeath where
  -- After identifying the second James coordinate with the Whitehead
  -- square, its next suspension vanishes in every degree.
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StemSeven.TorsionTransfer using (Inverse)
  import OddJamesSuspension
  import OddJamesWhitehead

  module At (r p : ℕ) (u : Inverse p 2) (t : ℕ) where
    private module M = OddJamesSuspension.At r p u t
    private module W = OddJamesWhitehead.At r p u t
    E = W.next
    abstract
      kill : (x : fst M.High) → isInKer E (fst M.axis x)
      kill x = cong (fst E) (W.compare x) ∙ W.kill x

open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import StemSeven.TorsionTransfer using (inverse)
open import TwoCyclicMarks using (module Cyclic; module Pair)
open import ChosenCharts using (C; _⊕_)
open import TwentyEightNine using (A₉; E₇; E₈)
open import TwentyNinthFourth using (Fourth; high)
open import TwentyEighthTernary using (commutator)
import TwentySevenIntegral
import TwentyCyclicFactors as F

import ThirteenComplete
open IsGroupHom

abstract
  killed : isInKer E₈ commutator
  killed = OddJamesCommutatorDeath.At.kill 2 3 (inverse 3 2 2 1 refl) 19 ThirteenComplete.αβ

module With (v : fst A₉) (p : Fourth (fst high v)) where
  open TwentySevenIntegral.With v p
  private
    i : GroupHom (C 24) (C 24 ⊕ C 3)
    i = (λ x → x , fzero) , makeIsGroupHom
      (λ _ _ → ≡-× refl (sym (GroupStr.·IdR (snd (C 3)) fzero)))
    q : GroupHom (C 24 ⊕ C 3) (C 24)
    q = fst , makeIsGroupHom λ _ _ → refl
    f = GroupEquiv→GroupHom seven
    g = GroupEquiv→GroupHom eight
    h = GroupEquiv→GroupHom nine

  abstract
    right : fst (fst eight) (fzero , fone) ≡ commutator
    right = cong (λ z → fst (fst M.table) (fst z , snd z , fone))
      (pres1 (snd F.CRT.chart)) ∙ other-eight

    include : (x : fst (C 24)) → fst E₇ (fst (fst seven) x) ≡ fst (fst eight) (x , fzero)
    include = Cyclic.agree 23 (compGroupHom f E₇) (compGroupHom i g) suspend-seven

    project : (z : fst (C 24 ⊕ C 3)) → fst E₈ (fst (fst eight) z) ≡ fst (fst nine) (fst z)
    project = Pair.agree 23 2 (compGroupHom g E₈) (compGroupHom q h) suspend-eight
      (cong (fst E₈) right ∙ killed ∙ sym (pres1 (snd h)))
