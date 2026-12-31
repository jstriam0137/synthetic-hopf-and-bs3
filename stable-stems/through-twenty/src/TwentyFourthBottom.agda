{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFourthBottom where

-- The quaternionic splitting and the chart on S³ give 64 elements in π₂₄(S⁴).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import ChosenCharts using (_⊕_)
open import BinaryFlagChart using (Bit; Plane; Four)
open import BinaryAscent using (Lower)
open import SplitKernel using (Klein)
open import PeriodCharts using (along; both; period)
open import RelativeMultiple using (Killed)
open import BoundedSuspension using (Bounded)
open import UnstableClient using (quaternionic)
import SeventeenSeven

A₃ = π'Gr 22 (S₊∙ 3)
A₄ = π'Gr 23 (S₊∙ 4)
A₅ = π'Gr 24 (S₊∙ 5)
E₃ = suspMapπ'Hom {A = S₊∙ 3} 22
E₄ = suspMapπ'Hom {A = S₊∙ 4} 23
c₄ = π'-comm 22 {A = S₊∙ 4}
c₅ = π'-comm 23 {A = S₊∙ 5}

module Given (e : GroupEquiv Klein A₃) where
  q : GroupEquiv (Four ⊕ Klein) A₄
  q = compGroupEquiv (GroupEquivDirProd SeventeenSeven.twenty-four-seven e) (quaternionic 22)

  private
    plane : Fin 4 ≃ fst Plane
    plane = invEquiv (factorEquiv {2} {2})

    cube : Fin 16 ≃ fst Four
    cube = compEquiv (invEquiv (factorEquiv {2} {8}))
      (≃-× (idEquiv _) (compEquiv (invEquiv (factorEquiv {2} {4}))
        (≃-× (idEquiv _) plane)))

    small = compEquiv plane (fst e)
    pair : Fin 64 ≃ fst A₄
    pair = compEquiv (invEquiv (factorEquiv {16} {4})) (compEquiv (≃-× cube plane) (fst q))

  abstract
    three : Bound 4 (fst A₃)
    three = equivalence-bound small (fin-bound 4)

    two : Killed 2 A₄
    two = along 2 (quaternionic 22) (both {π'Gr 23 (S₊∙ 7)} {A₃} 2
      SeventeenSeven.At.exponent (along 2 e (both {Bit} {Bit} 2 (period 1 1) (period 1 1))))

    finite : Bounded A₄
    finite = T.∣ 1 , two ∣₁

    four : Lower {A₄} 64 c₄
    four = T.∣ 1 , (λ i → fst pair i , two (fst pair i)) , (λ {i} {j} t →
      sym (retEq pair i) ∙ cong (invEq pair) (cong fst t) ∙ retEq pair j) ∣₁
