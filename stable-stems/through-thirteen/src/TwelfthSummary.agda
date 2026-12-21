{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 #-}
module TwelfthSummary where

-- Supplement to Summary. Only Cubical library types occur here.
-- π'Gr j denotes π_(j+1). The parameter k is the distance from
-- the beginning of the stable range.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isSurjective)

record Results : Type₁ where
  field
    nineteen-seven : isContr (π' 19 (S₊∙ 7))
    twenty-eight : isContr (π' 20 (S₊∙ 8))
    twenty-one-nine : isContr (π' 21 (S₊∙ 9))
    twenty-two-ten : GroupEquiv (ℤGroup/ 12) (π'Gr 21 (S₊∙ 10))
    twenty-three-eleven : GroupEquiv (ℤGroup/ 2) (π'Gr 22 (S₊∙ 11))
    twenty-four-twelve : GroupEquiv (DirProd (ℤGroup/ 2) (ℤGroup/ 2)) (π'Gr 23 (S₊∙ 12))
    twenty-five-thirteen : GroupEquiv (ℤGroup/ 2) (π'Gr 24 (S₊∙ 13))
    stable : (k : ℕ) → isContr (π' (2 + (k + 24)) (S₊∙ (2 + (k + 12))))

    -- E from π₂₅(S¹²) to π₂₆(S¹³), one stem higher.
    onto : isSurjective (suspMapπ'Hom {A = S₊∙ 12} 24)

open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isMono; isInIm; isInKer)
open import Cubical.Data.Sigma using (_×_)

-- An explicit subgroup chart with the two inclusions stated separately.
represents : (G H : Group₀) → (fst H → Type₀) → Type₀
represents G H P = Σ[ f ∈ GroupHom G H ] isMono f ×
  (((x : fst G) → P (fst f x)) × ((y : fst H) → P y → isInIm f y))

private
  C : ℕ → Group₀
  C m = ℤGroup/ m
  infixr 6 _⊕_
  _⊕_ : Group₀ → Group₀ → Group₀
  _⊕_ = DirProd
  K = C 2 ⊕ C 2
  P = C 2 ⊕ K

  D = π'Gr 14 (S₊∙ 3)
  A = π'Gr 15 (S₊∙ 4)
  B = π'Gr 16 (S₊∙ 5)

-- Integral results in the lower dimensions. Splittings are actual
-- equivalences even where the cyclic coordinates require a choice.
record Integral : Type₁ where
  field
    fourteen-two : ∥ GroupEquiv ((C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 13 (S₊∙ 2)) ∥₁
    fifteen-three-split : GroupEquiv (π'Gr 11 (S₊∙ 3)) D
    fifteen-three : ∥ GroupEquiv K D ∥₁
    sixteen-four-split : GroupEquiv (π'Gr 15 (S₊∙ 7) ⊕ π'Gr 11 (S₊∙ 3)) A
    sixteen-four : ∥ GroupEquiv ((P ⊕ C 2) ⊕ K) A ∥₁
    seventeen-five-split : GroupEquiv (C 2 ⊕ π'Gr 11 (S₊∙ 3)) B
    seventeen-five : ∥ GroupEquiv P B ∥₁
    eighteen-six : GroupEquiv (C 240) (π'Gr 17 (S₊∙ 6))
    suspension-kernel : ∥ represents K B (isInKer (suspMapπ'Hom {A = S₊∙ 5} 16)) ∥₁


-- The four charts still involving choices on this diagonal.
record Coordinates : Type₁ where
  field
    fourteen-two : GroupEquiv ((C 4 ⊕ K) ⊕ C 3 ⊕ C 7) (π'Gr 13 (S₊∙ 2))
    fifteen-three : GroupEquiv K D
    sixteen-four : GroupEquiv ((P ⊕ C 2) ⊕ K) A
    seventeen-five : GroupEquiv P B
