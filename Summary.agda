{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Summary where

-- Statements only. All types in this file come from Cubical Agda.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed; typ; _≃∙_; _→∙_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)

-- The Hopf invariant one theorem in its H-space formulation.
record Geometry : Type₂ where
  field
    real : HSpace (S₊∙ 0)
    complex : HSpace (S₊∙ 1)
    quaternionic : HSpace (S₊∙ 3)
    octonionic : HSpace (S₊∙ 7)
    only-four : (n : ℕ) → HSpace (S₊∙ n) →
      (n ≡ 0) ⊎ ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)))

    BS³ : Pointed (ℓ-suc ℓ-zero)
    connected : isConnected 2 (typ BS³)
    loops : Ω BS³ ≃∙ S₊∙ 3
    projection : S₊∙ 15 →∙ S₊∙ 8
    fibre : π'LES.fib projection ≃∙ S₊∙ 7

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

-- Each chart runs from the displayed group to the homotopy group.
-- All equivalences here are supplied without propositional truncation.
record StableStems : Type₁ where
  field
    zero : (k : ℕ) → GroupEquiv (ℤGroup) (Stable 0 k)
    one : (k : ℕ) → GroupEquiv (C 2) (Stable 1 k)
    two : (k : ℕ) → GroupEquiv (C 2) (Stable 2 k)
    three : (k : ℕ) → GroupEquiv (C 24) (Stable 3 k)
    four : (k : ℕ) → isContr (fst (Stable 4 k))
    five : (k : ℕ) → isContr (fst (Stable 5 k))
    six : (k : ℕ) → GroupEquiv (C 2) (Stable 6 k)
    seven : (k : ℕ) → GroupEquiv (C 240) (Stable 7 k)
    eight : (k : ℕ) → GroupEquiv (K) (Stable 8 k)
    nine : (k : ℕ) → GroupEquiv (P) (Stable 9 k)
    ten : (k : ℕ) → GroupEquiv (C 6) (Stable 10 k)
    eleven : (k : ℕ) → GroupEquiv (C 504) (Stable 11 k)
    twelve : (k : ℕ) → isContr (fst (Stable 12 k))
    thirteen : (k : ℕ) → GroupEquiv (C 3) (Stable 13 k)

-- In the field names the two numbers give the degree and sphere.
-- This covers the remaining entries through stem thirteen and π₁₆(S²).
record Unstable : Type₁ where
  field
    diagonal : (m : ℕ) → GroupEquiv (π'Gr m (S₊∙ (suc m))) ℤGroup
    circle : (m : ℕ) → isContr (π' (2 + m) (S₊∙ 1))
    fifteen-four-splitting : GroupEquiv (P ⊕ π'Gr 13 (S₊∙ 3)) (π'Gr 14 (S₊∙ 4))

    -- S^2
    three-two : GroupEquiv (ℤGroup) (π'Gr 2 (S₊∙ 2))
    four-two : GroupEquiv (C 2) (π'Gr 3 (S₊∙ 2))
    five-two : GroupEquiv (C 2) (π'Gr 4 (S₊∙ 2))
    six-two : GroupEquiv (C 12) (π'Gr 5 (S₊∙ 2))
    seven-two : GroupEquiv (C 2) (π'Gr 6 (S₊∙ 2))
    eight-two : GroupEquiv (C 2) (π'Gr 7 (S₊∙ 2))
    nine-two : GroupEquiv (C 3) (π'Gr 8 (S₊∙ 2))
    ten-two : GroupEquiv (C 15) (π'Gr 9 (S₊∙ 2))
    eleven-two : GroupEquiv (C 2) (π'Gr 10 (S₊∙ 2))
    twelve-two : GroupEquiv (K) (π'Gr 11 (S₊∙ 2))
    thirteen-two : GroupEquiv (C 4 ⊕ C 2 ⊕ C 3) (π'Gr 12 (S₊∙ 2))
    fourteen-two : GroupEquiv ((C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 13 (S₊∙ 2))
    fifteen-two : GroupEquiv (K) (π'Gr 14 (S₊∙ 2))
    sixteen-two : GroupEquiv (C 2 ⊕ C 3) (π'Gr 15 (S₊∙ 2))

    -- S^3
    five-three : GroupEquiv (C 2) (π'Gr 4 (S₊∙ 3))
    six-three : GroupEquiv (C 12) (π'Gr 5 (S₊∙ 3))
    seven-three : GroupEquiv (C 2) (π'Gr 6 (S₊∙ 3))
    eight-three : GroupEquiv (C 2) (π'Gr 7 (S₊∙ 3))
    nine-three : GroupEquiv (C 3) (π'Gr 8 (S₊∙ 3))
    ten-three : GroupEquiv (C 15) (π'Gr 9 (S₊∙ 3))
    eleven-three : GroupEquiv (C 2) (π'Gr 10 (S₊∙ 3))
    twelve-three : GroupEquiv (K) (π'Gr 11 (S₊∙ 3))
    thirteen-three : GroupEquiv (C 4 ⊕ C 2 ⊕ C 3) (π'Gr 12 (S₊∙ 3))
    fourteen-three : GroupEquiv ((C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 13 (S₊∙ 3))
    fifteen-three : GroupEquiv (K) (π'Gr 14 (S₊∙ 3))
    sixteen-three : GroupEquiv (C 2 ⊕ C 3) (π'Gr 15 (S₊∙ 3))

    -- S^4
    seven-four : GroupEquiv (ℤGroup ⊕ C 12) (π'Gr 6 (S₊∙ 4))
    eight-four : GroupEquiv (K) (π'Gr 7 (S₊∙ 4))
    nine-four : GroupEquiv (K) (π'Gr 8 (S₊∙ 4))
    ten-four : GroupEquiv (C 24 ⊕ C 3) (π'Gr 9 (S₊∙ 4))
    eleven-four : GroupEquiv (C 15) (π'Gr 10 (S₊∙ 4))
    twelve-four : GroupEquiv (C 2) (π'Gr 11 (S₊∙ 4))
    thirteen-four : GroupEquiv (P) (π'Gr 12 (S₊∙ 4))
    fourteen-four : GroupEquiv (C 120 ⊕ C 4 ⊕ C 2 ⊕ C 3) (π'Gr 13 (S₊∙ 4))
    fifteen-four : GroupEquiv (P ⊕ (C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 14 (S₊∙ 4))
    sixteen-four : GroupEquiv ((P ⊕ C 2) ⊕ K) (π'Gr 15 (S₊∙ 4))
    seventeen-four : GroupEquiv ((C 8 ⊕ C 2 ⊕ C 3) ⊕ C 2 ⊕ C 3) (π'Gr 16 (S₊∙ 4))

    -- S^5
    nine-five : GroupEquiv (C 2) (π'Gr 8 (S₊∙ 5))
    ten-five : GroupEquiv (C 2) (π'Gr 9 (S₊∙ 5))
    eleven-five : GroupEquiv (C 2) (π'Gr 10 (S₊∙ 5))
    twelve-five : GroupEquiv (C 30) (π'Gr 11 (S₊∙ 5))
    thirteen-five : GroupEquiv (C 2) (π'Gr 12 (S₊∙ 5))
    fourteen-five : GroupEquiv (P) (π'Gr 13 (S₊∙ 5))
    fifteen-five : GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) (π'Gr 14 (S₊∙ 5))
    sixteen-five : GroupEquiv (K ⊕ C 504) (π'Gr 15 (S₊∙ 5))
    seventeen-five : GroupEquiv (P) (π'Gr 16 (S₊∙ 5))
    eighteen-five : GroupEquiv ((C 3 ⊕ C 2) ⊕ C 2) (π'Gr 17 (S₊∙ 5))

    -- S^6
    eleven-six : GroupEquiv (ℤGroup) (π'Gr 10 (S₊∙ 6))
    twelve-six : GroupEquiv (C 2) (π'Gr 11 (S₊∙ 6))
    thirteen-six : GroupEquiv (C 60) (π'Gr 12 (S₊∙ 6))
    fourteen-six : GroupEquiv (C 24 ⊕ C 2) (π'Gr 13 (S₊∙ 6))
    fifteen-six : GroupEquiv (P) (π'Gr 14 (S₊∙ 6))
    sixteen-six : GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) (π'Gr 15 (S₊∙ 6))
    seventeen-six : GroupEquiv (C 4 ⊕ C 504) (π'Gr 16 (S₊∙ 6))
    eighteen-six : GroupEquiv (C 240) (π'Gr 17 (S₊∙ 6))
    nineteen-six : GroupEquiv (C 3 ⊕ C 2) (π'Gr 18 (S₊∙ 6))

    -- S^7
    thirteen-seven : GroupEquiv (C 2) (π'Gr 12 (S₊∙ 7))
    fourteen-seven : GroupEquiv (C 120) (π'Gr 13 (S₊∙ 7))
    fifteen-seven : GroupEquiv (P) (π'Gr 14 (S₊∙ 7))
    sixteen-seven : GroupEquiv (P ⊕ C 2) (π'Gr 15 (S₊∙ 7))
    seventeen-seven : GroupEquiv (C 8 ⊕ C 2 ⊕ C 3) (π'Gr 16 (S₊∙ 7))
    eighteen-seven : GroupEquiv (C 2 ⊕ C 504) (π'Gr 17 (S₊∙ 7))
    nineteen-seven : isContr (π' 19 (S₊∙ 7))
    twenty-seven : GroupEquiv (C 3 ⊕ C 2) (π'Gr 19 (S₊∙ 7))

    -- S^8
    fifteen-eight : GroupEquiv (ℤGroup ⊕ C 120) (π'Gr 14 (S₊∙ 8))
    sixteen-eight : GroupEquiv (P ⊕ C 2) (π'Gr 15 (S₊∙ 8))
    seventeen-eight : GroupEquiv ((C 2 ⊕ P) ⊕ C 2) (π'Gr 16 (S₊∙ 8))
    eighteen-eight : GroupEquiv (C 24 ⊕ C 8 ⊕ C 2 ⊕ C 3) (π'Gr 17 (S₊∙ 8))
    nineteen-eight : GroupEquiv (C 2 ⊕ C 504) (π'Gr 18 (S₊∙ 8))
    twenty-eight : isContr (π' 20 (S₊∙ 8))
    twenty-one-eight : GroupEquiv (C 2 ⊕ C 3 ⊕ C 2) (π'Gr 20 (S₊∙ 8))

    -- S^9
    seventeen-nine : GroupEquiv (P) (π'Gr 16 (S₊∙ 9))
    eighteen-nine : GroupEquiv (C 2 ⊕ P) (π'Gr 17 (S₊∙ 9))
    nineteen-nine : GroupEquiv (C 8 ⊕ C 2 ⊕ C 3) (π'Gr 18 (S₊∙ 9))
    twenty-nine : GroupEquiv (C 2 ⊕ C 504) (π'Gr 19 (S₊∙ 9))
    twenty-one-nine : isContr (π' 21 (S₊∙ 9))
    twenty-two-nine : GroupEquiv (C 2 ⊕ C 3) (π'Gr 21 (S₊∙ 9))

    -- S^10
    nineteen-ten : GroupEquiv (ℤGroup ⊕ P) (π'Gr 18 (S₊∙ 10))
    twenty-ten : GroupEquiv (C 4 ⊕ C 2 ⊕ C 3) (π'Gr 19 (S₊∙ 10))
    twenty-one-ten : GroupEquiv (C 504) (π'Gr 20 (S₊∙ 10))
    twenty-two-ten : GroupEquiv (C 12) (π'Gr 21 (S₊∙ 10))
    twenty-three-ten : GroupEquiv (C 2 ⊕ C 3) (π'Gr 22 (S₊∙ 10))

    -- S^11
    twenty-one-eleven : GroupEquiv (C 2 ⊕ C 2 ⊕ C 3) (π'Gr 20 (S₊∙ 11))
    twenty-two-eleven : GroupEquiv (C 504) (π'Gr 21 (S₊∙ 11))
    twenty-three-eleven : GroupEquiv (C 2) (π'Gr 22 (S₊∙ 11))
    twenty-four-eleven : GroupEquiv ((C 2 ⊕ C 3) ⊕ C 2) (π'Gr 23 (S₊∙ 11))

    -- S^12
    twenty-three-twelve : GroupEquiv (ℤGroup ⊕ C 504) (π'Gr 22 (S₊∙ 12))
    twenty-four-twelve : GroupEquiv (K) (π'Gr 23 (S₊∙ 12))
    twenty-five-twelve : GroupEquiv ((C 3 ⊕ C 2) ⊕ C 2) (π'Gr 24 (S₊∙ 12))

    -- S^13
    twenty-five-thirteen : GroupEquiv (C 2) (π'Gr 24 (S₊∙ 13))
    twenty-six-thirteen : GroupEquiv (C 3 ⊕ C 2) (π'Gr 25 (S₊∙ 13))

    -- S^14
    twenty-seven-fourteen : GroupEquiv (ℤGroup ⊕ C 3) (π'Gr 26 (S₊∙ 14))
