{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChosenCharts where

-- The remaining fields of Summary, with actual group equivalences.
-- No imports from the project are needed to state the simultaneous problem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)

C : ℕ → Group₀
C n = ℤGroup/ n

infixr 6 _⊕_
_⊕_ : Group₀ → Group₀ → Group₀
_⊕_ = DirProd

K = C 2 ⊕ C 2
P = C 2 ⊕ K

-- π'Gr j denotes π_(j+1). For s fixed, n = s + 2 + k.
Stable : ℕ → ℕ → Group₀
Stable s k = π'Gr (suc (k + (s + s))) (S₊∙ (2 + (k + s)))

record Inputs : Type₁ where
  field
    fifteen-five : GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) (π'Gr 14 (S₊∙ 5))
    sixteen-five : GroupEquiv (K ⊕ C 504) (π'Gr 15 (S₊∙ 5))

record All : Type₁ where
  field
    nine : (k : ℕ) → GroupEquiv (P) (Stable 9 k)
    eleven : (k : ℕ) → GroupEquiv (C 504) (Stable 11 k)
    twelve-two : GroupEquiv (K) (π'Gr 11 (S₊∙ 2))
    thirteen-two : GroupEquiv (C 4 ⊕ C 2 ⊕ C 3) (π'Gr 12 (S₊∙ 2))
    fourteen-two : GroupEquiv ((C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 13 (S₊∙ 2))
    twelve-three : GroupEquiv (K) (π'Gr 11 (S₊∙ 3))
    thirteen-three : GroupEquiv (C 4 ⊕ C 2 ⊕ C 3) (π'Gr 12 (S₊∙ 3))
    fourteen-three : GroupEquiv ((C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 13 (S₊∙ 3))
    thirteen-four : GroupEquiv (P) (π'Gr 12 (S₊∙ 4))
    fourteen-four : GroupEquiv (C 120 ⊕ C 4 ⊕ C 2 ⊕ C 3) (π'Gr 13 (S₊∙ 4))
    fifteen-four : GroupEquiv (P ⊕ (C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 14 (S₊∙ 4))
    fourteen-five : GroupEquiv (P) (π'Gr 13 (S₊∙ 5))
    fifteen-five : GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) (π'Gr 14 (S₊∙ 5))
    sixteen-five : GroupEquiv (K ⊕ C 504) (π'Gr 15 (S₊∙ 5))
    fifteen-six : GroupEquiv (P) (π'Gr 14 (S₊∙ 6))
    sixteen-six : GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) (π'Gr 15 (S₊∙ 6))
    seventeen-six : GroupEquiv (C 4 ⊕ C 504) (π'Gr 16 (S₊∙ 6))
    sixteen-seven : GroupEquiv (P ⊕ C 2) (π'Gr 15 (S₊∙ 7))
    seventeen-seven : GroupEquiv (C 8 ⊕ C 2 ⊕ C 3) (π'Gr 16 (S₊∙ 7))
    eighteen-seven : GroupEquiv (C 2 ⊕ C 504) (π'Gr 17 (S₊∙ 7))
    seventeen-eight : GroupEquiv ((C 2 ⊕ P) ⊕ C 2) (π'Gr 16 (S₊∙ 8))
    eighteen-eight : GroupEquiv (C 24 ⊕ C 8 ⊕ C 2 ⊕ C 3) (π'Gr 17 (S₊∙ 8))
    nineteen-eight : GroupEquiv (C 2 ⊕ C 504) (π'Gr 18 (S₊∙ 8))
    eighteen-nine : GroupEquiv (C 2 ⊕ P) (π'Gr 17 (S₊∙ 9))
    twenty-nine : GroupEquiv (C 2 ⊕ C 504) (π'Gr 19 (S₊∙ 9))
    nineteen-ten : GroupEquiv (ℤGroup ⊕ P) (π'Gr 18 (S₊∙ 10))
    twenty-one-ten : GroupEquiv (C 504) (π'Gr 20 (S₊∙ 10))
    twenty-two-eleven : GroupEquiv (C 504) (π'Gr 21 (S₊∙ 11))
    twenty-three-twelve : GroupEquiv (ℤGroup ⊕ C 504) (π'Gr 22 (S₊∙ 12))

restrict : All → Inputs
Inputs.fifteen-five (restrict a) = All.fifteen-five a
Inputs.sixteen-five (restrict a) = All.sixteen-five a
