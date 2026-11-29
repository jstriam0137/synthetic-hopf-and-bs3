{-# OPTIONS --safe --cubical #-}

-- A concrete arithmetic control for QuaternionicOrder.
-- This module calculates in Z/24 only. It contains no identification
-- with a homotopy group and no formalized H-space counterexample.
module HopfStable.QuaternionicArithmeticControl where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; snotz)
  renaming (_·_ to _×ℕ_)
open import Cubical.Data.Int using (ℤ; pos) renaming (_+_ to _+ℤ_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin)
open import HopfStable.QuaternionicOrder

open HasExactOrder

G24 : Group₀
G24 = ℤGroup/ 24

zero24 one24 two24 three24 : fst G24
zero24 = 0 , tt
one24 = 1 , tt
two24 = 2 , tt
three24 = 3 , tt

-- The integer coordinate of every nonzero multiple below order 12
-- computes to a positive natural number. Only the inequality-proof
-- components of Fin require propositional identification.
two-order12 : HasExactOrder G24 12 two24
positive two-order12 = tt
annihilates two-order12 = toℕ-injective {k = 24} refl
minimal two-order12 (0 , _) h = refl
minimal two-order12 (1 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (2 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (3 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (4 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (5 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (6 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (7 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (8 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (9 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (10 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (11 , _) h = Empty.rec (snotz (cong fst h))
minimal two-order12 (suc (suc (suc (suc (suc (suc
  (suc (suc (suc (suc (suc (suc n))))))))))) , ())

double-one-is-two : pow G24 2 one24 ≡ two24
double-one-is-two = toℕ-injective {k = 24} refl

-- This deliberately exercises the abstract exact-order theorem with
-- a computed premise, rather than independently enumerating 24 cases.
one-order24 : HasExactOrder G24 24 one24
one-order24 = doubleOrder12→order24 G24 one24
  (subst (HasExactOrder G24 12) (sym double-one-is-two) two-order12)

three-order8 : HasExactOrder G24 8 three24
positive three-order8 = tt
annihilates three-order8 = toℕ-injective {k = 24} refl
minimal three-order8 (0 , _) h = refl
minimal three-order8 (1 , _) h = Empty.rec (snotz (cong fst h))
minimal three-order8 (2 , _) h = Empty.rec (snotz (cong fst h))
minimal three-order8 (3 , _) h = Empty.rec (snotz (cong fst h))
minimal three-order8 (4 , _) h = Empty.rec (snotz (cong fst h))
minimal three-order8 (5 , _) h = Empty.rec (snotz (cong fst h))
minimal three-order8 (6 , _) h = Empty.rec (snotz (cong fst h))
minimal three-order8 (7 , _) h = Empty.rec (snotz (cong fst h))
minimal three-order8 (suc (suc (suc (suc
  (suc (suc (suc (suc n))))))) , ())

-- The following is the coordinate formula (a,b) |-> a+2*b mod24.
-- It is an arithmetic function on representatives; no statement that
-- it models the suspension of an actual sphere map is assumed or proved.
LiftCoordinates : Type
LiftCoordinates = ℤ × Fin 12

coordinateFormula : LiftCoordinates → fst G24
coordinateFormula (a , b) = ℤ→Fin 23 (a +ℤ pos (2 ×ℕ fst b))

standardLift shiftedLift : LiftCoordinates
standardLift = pos 1 , (0 , tt)
shiftedLift = pos 1 , (1 , tt)

same-free-coordinate : fst standardLift ≡ fst shiftedLift
same-free-coordinate = refl

standard-coordinate : coordinateFormula standardLift ≡ one24
standard-coordinate = toℕ-injective {k = 24} refl

shifted-coordinate : coordinateFormula shiftedLift ≡ three24
shifted-coordinate = toℕ-injective {k = 24} refl

standard-lift-order24 : HasExactOrder G24 24 (coordinateFormula standardLift)
standard-lift-order24 =
  subst (HasExactOrder G24 24) (sym standard-coordinate) one-order24

shifted-lift-order8 : HasExactOrder G24 8 (coordinateFormula shiftedLift)
shifted-lift-order8 =
  subst (HasExactOrder G24 8) (sym shifted-coordinate) three-order8

-- Explicitly rules out a claimed order-24 certificate for the shifted
-- coordinate, using its already checked annihilation by 8.
shifted-lift-not-order24 :
  HasExactOrder G24 24 (coordinateFormula shiftedLift) → ⊥
shifted-lift-not-order24 claimed =
  snotz (minimal claimed (8 , tt) (annihilates shifted-lift-order8))
