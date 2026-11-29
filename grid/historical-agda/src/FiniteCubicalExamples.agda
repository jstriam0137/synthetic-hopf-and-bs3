{-# OPTIONS --cubical --safe #-}

-- Companion to `Finite cubical realization and the four Hopf fibrations`.
-- Generated closed examples; NOT kernel-checked in the authoring environment.
-- No postulate, hole, termination override, or custom cubical rule is introduced.
module FiniteCubicalExamples where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical
  using (I; i0; i1)
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_;
            primHComp to hcomp)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)


data Simplex3 : Set where
  s3cA1B1 : Simplex3
  s3cA2B2 : Simplex3
  s3cA3B3 : Simplex3
  s3cA4B4 : Simplex3
  s3cA5B5 : Simplex3
  s3cA6B6 : Simplex3
  s3cA7B7 : Simplex3
  s3cA1B3 : PathP (λ u0 → Simplex3) s3cA1B1 s3cA3B3
  s3cA1B5 : PathP (λ u0 → Simplex3) s3cA1B1 s3cA5B5
  s3cA2B3 : PathP (λ u0 → Simplex3) s3cA2B2 s3cA3B3
  s3cA2B6 : PathP (λ u0 → Simplex3) s3cA2B2 s3cA6B6
  s3cA3B7 : PathP (λ u0 → Simplex3) s3cA3B3 s3cA7B7
  s3cA4B5 : PathP (λ u0 → Simplex3) s3cA4B4 s3cA5B5
  s3cA4B6 : PathP (λ u0 → Simplex3) s3cA4B4 s3cA6B6
  s3cA5B7 : PathP (λ u0 → Simplex3) s3cA5B5 s3cA7B7
  s3cA6B7 : PathP (λ u0 → Simplex3) s3cA6B6 s3cA7B7
  s3cA1B7 : PathP (λ u0 → PathP (λ u1 → Simplex3) (s3cA1B3 u0) (s3cA5B7 u0)) s3cA1B5 s3cA3B7
  s3cA2B7 : PathP (λ u0 → PathP (λ u1 → Simplex3) (s3cA2B3 u0) (s3cA6B7 u0)) s3cA2B6 s3cA3B7
  s3cA4B7 : PathP (λ u0 → PathP (λ u1 → Simplex3) (s3cA4B5 u0) (s3cA6B7 u0)) s3cA4B6 s3cA5B7

contractSimplex3 : (x : Simplex3) → x ≡ s3cA7B7
contractSimplex3 s3cA1B1 j = (s3cA1B7 j j)
contractSimplex3 s3cA2B2 j = (s3cA2B7 j j)
contractSimplex3 s3cA3B3 j = (s3cA3B7 j)
contractSimplex3 s3cA4B4 j = (s3cA4B7 j j)
contractSimplex3 s3cA5B5 j = (s3cA5B7 j)
contractSimplex3 s3cA6B6 j = (s3cA6B7 j)
contractSimplex3 s3cA7B7 j = s3cA7B7
contractSimplex3 (s3cA1B3 u0) j = (s3cA1B7 (j ∨ u0) j)
contractSimplex3 (s3cA1B5 u0) j = (s3cA1B7 j (j ∨ u0))
contractSimplex3 (s3cA2B3 u0) j = (s3cA2B7 (j ∨ u0) j)
contractSimplex3 (s3cA2B6 u0) j = (s3cA2B7 j (j ∨ u0))
contractSimplex3 (s3cA3B7 u0) j = (s3cA3B7 (j ∨ u0))
contractSimplex3 (s3cA4B5 u0) j = (s3cA4B7 (j ∨ u0) j)
contractSimplex3 (s3cA4B6 u0) j = (s3cA4B7 j (j ∨ u0))
contractSimplex3 (s3cA5B7 u0) j = (s3cA5B7 (j ∨ u0))
contractSimplex3 (s3cA6B7 u0) j = (s3cA6B7 (j ∨ u0))
contractSimplex3 (s3cA1B7 u0 u1) j = (s3cA1B7 (j ∨ u0) (j ∨ u1))
contractSimplex3 (s3cA2B7 u0 u1) j = (s3cA2B7 (j ∨ u0) (j ∨ u1))
contractSimplex3 (s3cA4B7 u0 u1) j = (s3cA4B7 (j ∨ u0) (j ∨ u1))

fatMap : Simplex3 → Simplex3
fatMap s3cA1B1 = s3cA3B3
fatMap s3cA2B2 = s3cA6B6
fatMap s3cA3B3 = s3cA7B7
fatMap s3cA4B4 = s3cA4B4
fatMap s3cA5B5 = s3cA7B7
fatMap s3cA6B6 = s3cA6B6
fatMap s3cA7B7 = s3cA7B7
fatMap (s3cA1B3 u0) = (s3cA3B7 u0)
fatMap (s3cA1B5 u0) = (s3cA3B7 u0)
fatMap (s3cA2B3 u0) = (s3cA6B7 u0)
fatMap (s3cA2B6 u0) = s3cA6B6
fatMap (s3cA3B7 u0) = s3cA7B7
fatMap (s3cA4B5 u0) = (s3cA4B7 u0 u0)
fatMap (s3cA4B6 u0) = (s3cA4B6 u0)
fatMap (s3cA5B7 u0) = s3cA7B7
fatMap (s3cA6B7 u0) = (s3cA6B7 u0)
fatMap (s3cA1B7 u0 u1) = (s3cA3B7 (u0 ∨ u1))
fatMap (s3cA2B7 u0 u1) = (s3cA6B7 u0)
fatMap (s3cA4B7 u0 u1) = (s3cA4B7 u0 (u0 ∨ u1))

fatAgain : Simplex3 → Simplex3
fatAgain s3cA1B1 = s3cA1B1
fatAgain s3cA2B2 = s3cA5B5
fatAgain s3cA3B3 = s3cA5B5
fatAgain s3cA4B4 = s3cA6B6
fatAgain s3cA5B5 = s3cA7B7
fatAgain s3cA6B6 = s3cA7B7
fatAgain s3cA7B7 = s3cA7B7
fatAgain (s3cA1B3 u0) = (s3cA1B5 u0)
fatAgain (s3cA1B5 u0) = (s3cA1B7 u0 u0)
fatAgain (s3cA2B3 u0) = s3cA5B5
fatAgain (s3cA2B6 u0) = (s3cA5B7 u0)
fatAgain (s3cA3B7 u0) = (s3cA5B7 u0)
fatAgain (s3cA4B5 u0) = (s3cA6B7 u0)
fatAgain (s3cA4B6 u0) = (s3cA6B7 u0)
fatAgain (s3cA5B7 u0) = s3cA7B7
fatAgain (s3cA6B7 u0) = s3cA7B7
fatAgain (s3cA1B7 u0 u1) = (s3cA1B7 u1 (u0 ∨ u1))
fatAgain (s3cA2B7 u0 u1) = (s3cA5B7 u1)
fatAgain (s3cA4B7 u0 u1) = (s3cA6B7 (u0 ∨ u1))

fatComposite : Simplex3 → Simplex3
fatComposite s3cA1B1 = s3cA5B5
fatComposite s3cA2B2 = s3cA7B7
fatComposite s3cA3B3 = s3cA7B7
fatComposite s3cA4B4 = s3cA6B6
fatComposite s3cA5B5 = s3cA7B7
fatComposite s3cA6B6 = s3cA7B7
fatComposite s3cA7B7 = s3cA7B7
fatComposite (s3cA1B3 u0) = (s3cA5B7 u0)
fatComposite (s3cA1B5 u0) = (s3cA5B7 u0)
fatComposite (s3cA2B3 u0) = s3cA7B7
fatComposite (s3cA2B6 u0) = s3cA7B7
fatComposite (s3cA3B7 u0) = s3cA7B7
fatComposite (s3cA4B5 u0) = (s3cA6B7 u0)
fatComposite (s3cA4B6 u0) = (s3cA6B7 u0)
fatComposite (s3cA5B7 u0) = s3cA7B7
fatComposite (s3cA6B7 u0) = s3cA7B7
fatComposite (s3cA1B7 u0 u1) = (s3cA5B7 (u0 ∨ u1))
fatComposite (s3cA2B7 u0 u1) = s3cA7B7
fatComposite (s3cA4B7 u0 u1) = (s3cA6B7 (u0 ∨ u1))

fatComposition : (x : Simplex3) → fatAgain (fatMap x) ≡ fatComposite x
fatComposition s3cA1B1 j = fatComposite s3cA1B1
fatComposition s3cA2B2 j = fatComposite s3cA2B2
fatComposition s3cA3B3 j = fatComposite s3cA3B3
fatComposition s3cA4B4 j = fatComposite s3cA4B4
fatComposition s3cA5B5 j = fatComposite s3cA5B5
fatComposition s3cA6B6 j = fatComposite s3cA6B6
fatComposition s3cA7B7 j = fatComposite s3cA7B7
fatComposition (s3cA1B3 u0) j = fatComposite (s3cA1B3 u0)
fatComposition (s3cA1B5 u0) j = fatComposite (s3cA1B5 u0)
fatComposition (s3cA2B3 u0) j = fatComposite (s3cA2B3 u0)
fatComposition (s3cA2B6 u0) j = fatComposite (s3cA2B6 u0)
fatComposition (s3cA3B7 u0) j = fatComposite (s3cA3B7 u0)
fatComposition (s3cA4B5 u0) j = fatComposite (s3cA4B5 u0)
fatComposition (s3cA4B6 u0) j = fatComposite (s3cA4B6 u0)
fatComposition (s3cA5B7 u0) j = fatComposite (s3cA5B7 u0)
fatComposition (s3cA6B7 u0) j = fatComposite (s3cA6B7 u0)
fatComposition (s3cA1B7 u0 u1) j = fatComposite (s3cA1B7 u0 u1)
fatComposition (s3cA2B7 u0 u1) j = fatComposite (s3cA2B7 u0 u1)
fatComposition (s3cA4B7 u0 u1) j = fatComposite (s3cA4B7 u0 u1)

data Simplex4 : Set where
  s4cA10B10 : Simplex4
  s4cA11B11 : Simplex4
  s4cA12B12 : Simplex4
  s4cA13B13 : Simplex4
  s4cA14B14 : Simplex4
  s4cA15B15 : Simplex4
  s4cA1B1 : Simplex4
  s4cA2B2 : Simplex4
  s4cA3B3 : Simplex4
  s4cA4B4 : Simplex4
  s4cA5B5 : Simplex4
  s4cA6B6 : Simplex4
  s4cA7B7 : Simplex4
  s4cA8B8 : Simplex4
  s4cA9B9 : Simplex4
  s4cA10B11 : PathP (λ u0 → Simplex4) s4cA10B10 s4cA11B11
  s4cA10B14 : PathP (λ u0 → Simplex4) s4cA10B10 s4cA14B14
  s4cA11B15 : PathP (λ u0 → Simplex4) s4cA11B11 s4cA15B15
  s4cA12B13 : PathP (λ u0 → Simplex4) s4cA12B12 s4cA13B13
  s4cA12B14 : PathP (λ u0 → Simplex4) s4cA12B12 s4cA14B14
  s4cA13B15 : PathP (λ u0 → Simplex4) s4cA13B13 s4cA15B15
  s4cA14B15 : PathP (λ u0 → Simplex4) s4cA14B14 s4cA15B15
  s4cA1B3 : PathP (λ u0 → Simplex4) s4cA1B1 s4cA3B3
  s4cA1B5 : PathP (λ u0 → Simplex4) s4cA1B1 s4cA5B5
  s4cA1B9 : PathP (λ u0 → Simplex4) s4cA1B1 s4cA9B9
  s4cA2B10 : PathP (λ u0 → Simplex4) s4cA2B2 s4cA10B10
  s4cA2B3 : PathP (λ u0 → Simplex4) s4cA2B2 s4cA3B3
  s4cA2B6 : PathP (λ u0 → Simplex4) s4cA2B2 s4cA6B6
  s4cA3B11 : PathP (λ u0 → Simplex4) s4cA3B3 s4cA11B11
  s4cA3B7 : PathP (λ u0 → Simplex4) s4cA3B3 s4cA7B7
  s4cA4B12 : PathP (λ u0 → Simplex4) s4cA4B4 s4cA12B12
  s4cA4B5 : PathP (λ u0 → Simplex4) s4cA4B4 s4cA5B5
  s4cA4B6 : PathP (λ u0 → Simplex4) s4cA4B4 s4cA6B6
  s4cA5B13 : PathP (λ u0 → Simplex4) s4cA5B5 s4cA13B13
  s4cA5B7 : PathP (λ u0 → Simplex4) s4cA5B5 s4cA7B7
  s4cA6B14 : PathP (λ u0 → Simplex4) s4cA6B6 s4cA14B14
  s4cA6B7 : PathP (λ u0 → Simplex4) s4cA6B6 s4cA7B7
  s4cA7B15 : PathP (λ u0 → Simplex4) s4cA7B7 s4cA15B15
  s4cA8B10 : PathP (λ u0 → Simplex4) s4cA8B8 s4cA10B10
  s4cA8B12 : PathP (λ u0 → Simplex4) s4cA8B8 s4cA12B12
  s4cA8B9 : PathP (λ u0 → Simplex4) s4cA8B8 s4cA9B9
  s4cA9B11 : PathP (λ u0 → Simplex4) s4cA9B9 s4cA11B11
  s4cA9B13 : PathP (λ u0 → Simplex4) s4cA9B9 s4cA13B13
  s4cA10B15 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA10B11 u0) (s4cA14B15 u0)) s4cA10B14 s4cA11B15
  s4cA12B15 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA12B13 u0) (s4cA14B15 u0)) s4cA12B14 s4cA13B15
  s4cA1B11 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA1B3 u0) (s4cA9B11 u0)) s4cA1B9 s4cA3B11
  s4cA1B13 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA1B5 u0) (s4cA9B13 u0)) s4cA1B9 s4cA5B13
  s4cA1B7 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA1B3 u0) (s4cA5B7 u0)) s4cA1B5 s4cA3B7
  s4cA2B11 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA2B3 u0) (s4cA10B11 u0)) s4cA2B10 s4cA3B11
  s4cA2B14 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA2B6 u0) (s4cA10B14 u0)) s4cA2B10 s4cA6B14
  s4cA2B7 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA2B3 u0) (s4cA6B7 u0)) s4cA2B6 s4cA3B7
  s4cA3B15 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA3B7 u0) (s4cA11B15 u0)) s4cA3B11 s4cA7B15
  s4cA4B13 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA4B5 u0) (s4cA12B13 u0)) s4cA4B12 s4cA5B13
  s4cA4B14 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA4B6 u0) (s4cA12B14 u0)) s4cA4B12 s4cA6B14
  s4cA4B7 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA4B5 u0) (s4cA6B7 u0)) s4cA4B6 s4cA5B7
  s4cA5B15 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA5B7 u0) (s4cA13B15 u0)) s4cA5B13 s4cA7B15
  s4cA6B15 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA6B7 u0) (s4cA14B15 u0)) s4cA6B14 s4cA7B15
  s4cA8B11 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA8B9 u0) (s4cA10B11 u0)) s4cA8B10 s4cA9B11
  s4cA8B13 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA8B9 u0) (s4cA12B13 u0)) s4cA8B12 s4cA9B13
  s4cA8B14 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA8B10 u0) (s4cA12B14 u0)) s4cA8B12 s4cA10B14
  s4cA9B15 : PathP (λ u0 → PathP (λ u1 → Simplex4) (s4cA9B11 u0) (s4cA13B15 u0)) s4cA9B13 s4cA11B15
  s4cA1B15 : PathP (λ u0 → PathP (λ u1 → PathP (λ u2 → Simplex4) (s4cA1B7 u0 u1) (s4cA9B15 u0 u1)) (s4cA1B11 u0) (s4cA5B15 u0)) s4cA1B13 s4cA3B15
  s4cA2B15 : PathP (λ u0 → PathP (λ u1 → PathP (λ u2 → Simplex4) (s4cA2B7 u0 u1) (s4cA10B15 u0 u1)) (s4cA2B11 u0) (s4cA6B15 u0)) s4cA2B14 s4cA3B15
  s4cA4B15 : PathP (λ u0 → PathP (λ u1 → PathP (λ u2 → Simplex4) (s4cA4B7 u0 u1) (s4cA12B15 u0 u1)) (s4cA4B13 u0) (s4cA6B15 u0)) s4cA4B14 s4cA5B15
  s4cA8B15 : PathP (λ u0 → PathP (λ u1 → PathP (λ u2 → Simplex4) (s4cA8B11 u0 u1) (s4cA12B15 u0 u1)) (s4cA8B13 u0) (s4cA10B15 u0)) s4cA8B14 s4cA9B15

contractSimplex4 : (x : Simplex4) → x ≡ s4cA15B15
contractSimplex4 s4cA10B10 j = (s4cA10B15 j j)
contractSimplex4 s4cA11B11 j = (s4cA11B15 j)
contractSimplex4 s4cA12B12 j = (s4cA12B15 j j)
contractSimplex4 s4cA13B13 j = (s4cA13B15 j)
contractSimplex4 s4cA14B14 j = (s4cA14B15 j)
contractSimplex4 s4cA15B15 j = s4cA15B15
contractSimplex4 s4cA1B1 j = (s4cA1B15 j j j)
contractSimplex4 s4cA2B2 j = (s4cA2B15 j j j)
contractSimplex4 s4cA3B3 j = (s4cA3B15 j j)
contractSimplex4 s4cA4B4 j = (s4cA4B15 j j j)
contractSimplex4 s4cA5B5 j = (s4cA5B15 j j)
contractSimplex4 s4cA6B6 j = (s4cA6B15 j j)
contractSimplex4 s4cA7B7 j = (s4cA7B15 j)
contractSimplex4 s4cA8B8 j = (s4cA8B15 j j j)
contractSimplex4 s4cA9B9 j = (s4cA9B15 j j)
contractSimplex4 (s4cA10B11 u0) j = (s4cA10B15 (j ∨ u0) j)
contractSimplex4 (s4cA10B14 u0) j = (s4cA10B15 j (j ∨ u0))
contractSimplex4 (s4cA11B15 u0) j = (s4cA11B15 (j ∨ u0))
contractSimplex4 (s4cA12B13 u0) j = (s4cA12B15 (j ∨ u0) j)
contractSimplex4 (s4cA12B14 u0) j = (s4cA12B15 j (j ∨ u0))
contractSimplex4 (s4cA13B15 u0) j = (s4cA13B15 (j ∨ u0))
contractSimplex4 (s4cA14B15 u0) j = (s4cA14B15 (j ∨ u0))
contractSimplex4 (s4cA1B3 u0) j = (s4cA1B15 (j ∨ u0) j j)
contractSimplex4 (s4cA1B5 u0) j = (s4cA1B15 j (j ∨ u0) j)
contractSimplex4 (s4cA1B9 u0) j = (s4cA1B15 j j (j ∨ u0))
contractSimplex4 (s4cA2B10 u0) j = (s4cA2B15 j j (j ∨ u0))
contractSimplex4 (s4cA2B3 u0) j = (s4cA2B15 (j ∨ u0) j j)
contractSimplex4 (s4cA2B6 u0) j = (s4cA2B15 j (j ∨ u0) j)
contractSimplex4 (s4cA3B11 u0) j = (s4cA3B15 j (j ∨ u0))
contractSimplex4 (s4cA3B7 u0) j = (s4cA3B15 (j ∨ u0) j)
contractSimplex4 (s4cA4B12 u0) j = (s4cA4B15 j j (j ∨ u0))
contractSimplex4 (s4cA4B5 u0) j = (s4cA4B15 (j ∨ u0) j j)
contractSimplex4 (s4cA4B6 u0) j = (s4cA4B15 j (j ∨ u0) j)
contractSimplex4 (s4cA5B13 u0) j = (s4cA5B15 j (j ∨ u0))
contractSimplex4 (s4cA5B7 u0) j = (s4cA5B15 (j ∨ u0) j)
contractSimplex4 (s4cA6B14 u0) j = (s4cA6B15 j (j ∨ u0))
contractSimplex4 (s4cA6B7 u0) j = (s4cA6B15 (j ∨ u0) j)
contractSimplex4 (s4cA7B15 u0) j = (s4cA7B15 (j ∨ u0))
contractSimplex4 (s4cA8B10 u0) j = (s4cA8B15 j (j ∨ u0) j)
contractSimplex4 (s4cA8B12 u0) j = (s4cA8B15 j j (j ∨ u0))
contractSimplex4 (s4cA8B9 u0) j = (s4cA8B15 (j ∨ u0) j j)
contractSimplex4 (s4cA9B11 u0) j = (s4cA9B15 (j ∨ u0) j)
contractSimplex4 (s4cA9B13 u0) j = (s4cA9B15 j (j ∨ u0))
contractSimplex4 (s4cA10B15 u0 u1) j = (s4cA10B15 (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA12B15 u0 u1) j = (s4cA12B15 (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA1B11 u0 u1) j = (s4cA1B15 (j ∨ u0) j (j ∨ u1))
contractSimplex4 (s4cA1B13 u0 u1) j = (s4cA1B15 j (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA1B7 u0 u1) j = (s4cA1B15 (j ∨ u0) (j ∨ u1) j)
contractSimplex4 (s4cA2B11 u0 u1) j = (s4cA2B15 (j ∨ u0) j (j ∨ u1))
contractSimplex4 (s4cA2B14 u0 u1) j = (s4cA2B15 j (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA2B7 u0 u1) j = (s4cA2B15 (j ∨ u0) (j ∨ u1) j)
contractSimplex4 (s4cA3B15 u0 u1) j = (s4cA3B15 (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA4B13 u0 u1) j = (s4cA4B15 (j ∨ u0) j (j ∨ u1))
contractSimplex4 (s4cA4B14 u0 u1) j = (s4cA4B15 j (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA4B7 u0 u1) j = (s4cA4B15 (j ∨ u0) (j ∨ u1) j)
contractSimplex4 (s4cA5B15 u0 u1) j = (s4cA5B15 (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA6B15 u0 u1) j = (s4cA6B15 (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA8B11 u0 u1) j = (s4cA8B15 (j ∨ u0) (j ∨ u1) j)
contractSimplex4 (s4cA8B13 u0 u1) j = (s4cA8B15 (j ∨ u0) j (j ∨ u1))
contractSimplex4 (s4cA8B14 u0 u1) j = (s4cA8B15 j (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA9B15 u0 u1) j = (s4cA9B15 (j ∨ u0) (j ∨ u1))
contractSimplex4 (s4cA1B15 u0 u1 u2) j = (s4cA1B15 (j ∨ u0) (j ∨ u1) (j ∨ u2))
contractSimplex4 (s4cA2B15 u0 u1 u2) j = (s4cA2B15 (j ∨ u0) (j ∨ u1) (j ∨ u2))
contractSimplex4 (s4cA4B15 u0 u1 u2) j = (s4cA4B15 (j ∨ u0) (j ∨ u1) (j ∨ u2))
contractSimplex4 (s4cA8B15 u0 u1 u2) j = (s4cA8B15 (j ∨ u0) (j ∨ u1) (j ∨ u2))

data Disk2 : Set where
  d00 : Disk2
  d01 : Disk2
  d10 : Disk2
  d11 : Disk2
  d0x : PathP (λ u0 → Disk2) d00 d01
  d1x : PathP (λ u0 → Disk2) d10 d11
  dx0 : PathP (λ u0 → Disk2) d00 d10
  dx1 : PathP (λ u0 → Disk2) d01 d11
  dxx : PathP (λ u0 → PathP (λ u1 → Disk2) (dx0 u0) (dx1 u0)) d0x d1x

data Boundary2 : Set where
  b00 : Boundary2
  b01 : Boundary2
  b10 : Boundary2
  b11 : Boundary2
  b0x : PathP (λ u0 → Boundary2) b00 b01
  b1x : PathP (λ u0 → Boundary2) b10 b11
  bx0 : PathP (λ u0 → Boundary2) b00 b10
  bx1 : PathP (λ u0 → Boundary2) b01 b11

inc : Boundary2 → Disk2
inc b00 = d00
inc b01 = d01
inc b10 = d10
inc b11 = d11
inc (b0x u0) = (d0x u0)
inc (b1x u0) = (d1x u0)
inc (bx0 u0) = (dx0 u0)
inc (bx1 u0) = (dx1 u0)

-- The given boundary homotopy is a WHOLE function on Boundary2.
module SquareExtension {ℓ : Level} {Y : Set ℓ}
  (f : Disk2 → Y) (h1 : Boundary2 → Y)
  (h : (b : Boundary2) → f (inc b) ≡ h1 b) where

  fill : I → I → I → Y
  fill u v j =
    hcomp
      (λ s → λ { (u = i0) → h (b0x v) (s ∧ j)
               ; (u = i1) → h (b1x v) (s ∧ j)
               ; (v = i0) → h (bx0 u) (s ∧ j)
               ; (v = i1) → h (bx1 u) (s ∧ j)
               ; (j = i0) → f (dxx u v) })
      (f (dxx u v))

  g : Disk2 → Y
  g d00 = h b00 i1
  g d01 = h b01 i1
  g d10 = h b10 i1
  g d11 = h b11 i1
  g (d0x u0) = h (b0x u0) i1
  g (d1x u0) = h (b1x u0) i1
  g (dx0 u0) = h (bx0 u0) i1
  g (dx1 u0) = h (bx1 u0) i1
  g (dxx u0 u1) = fill u0 u1 i1

  H : (x : Disk2) → f x ≡ g x
  H d00 j = h b00 j
  H d01 j = h b01 j
  H d10 j = h b10 j
  H d11 j = h b11 j
  H (d0x u0) j = h (b0x u0) j
  H (d1x u0) j = h (b1x u0) j
  H (dx0 u0) j = h (bx0 u0) j
  H (dx1 u0) j = h (bx1 u0) j
  H (dxx u0 u1) j = fill u0 u1 j

  restriction-g : (b : Boundary2) → g (inc b) ≡ h1 b
  restriction-g b00 j = h1 b00
  restriction-g b01 j = h1 b01
  restriction-g b10 j = h1 b10
  restriction-g b11 j = h1 b11
  restriction-g (b0x u0) j = h1 (b0x u0)
  restriction-g (b1x u0) j = h1 (b1x u0)
  restriction-g (bx0 u0) j = h1 (bx0 u0)
  restriction-g (bx1 u0) j = h1 (bx1 u0)

  -- The second endpoint varies along restriction-g. It is NOT
  -- silently treated as judgmentally equal to h1 at a variable b.
  restriction-H : (b : Boundary2) →
    PathP (λ j → f (inc b) ≡ restriction-g b j)
          (H (inc b)) (h b)
  restriction-H b00 j = h b00
  restriction-H b01 j = h b01
  restriction-H b10 j = h b10
  restriction-H b11 j = h b11
  restriction-H (b0x u0) j = h (b0x u0)
  restriction-H (b1x u0) j = h (b1x u0)
  restriction-H (bx0 u0) j = h (bx0 u0)
  restriction-H (bx1 u0) j = h (bx1 u0)

