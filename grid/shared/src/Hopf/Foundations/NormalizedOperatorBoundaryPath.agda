{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedOperatorBoundaryPath where

-- A point-preserving full operator path over an arbitrary complete
-- normalized boundary comparison. Its near normalization is chosen as
-- the actual face of this cube, so its far face is the original operator.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized; strictPrecomposeOperators)
import Hopf.Foundations.NormalizedCellOperators as Op

private
  variable ℓX ℓS ℓT ℓB : Level

module Construction {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B)
  {a b : NormalizedMap unit constant} (comparison : a ≡ b)
  (operator : Op.Operators unit constant b) where

  cell : (k : I) (s : S) → Σ X (λ y → fst (comparison k) s ≡ constant y)
  cell k s = fst (fst operator s) ,
    compPath-filler' (λ i → fst (comparison i) s) (snd (fst operator s)) (~ k)

  normal : (k : I) (x : X) →
    PathP (λ i → Σ X (λ y → snd (comparison k) x i ≡ constant y))
      (x , refl) (cell k (unit x))
  normal k x i = hcomp
    (λ l → λ { (i = i0) → x , compPath-filler' (refl {x = constant x}) refl (~ (k ∨ l))
               ; (i = i1) → cell k (unit x)
               ; (k = i1) → snd operator x i })
    (fst (snd operator x i) ,
      compPath-filler' (λ j → snd (comparison j) x i) (snd (snd operator x i)) (~ k))

  prepend : Op.Operators unit constant a
  prepend = cell i0 , normal i0

  path : PathP (λ i → Op.Operators unit constant (comparison i)) prepend operator
  path i = cell i , normal i

  point : (s : S) → fst (fst prepend s) ≡ fst (fst operator s)
  point s = refl

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
  (unit : X → S) (pre : S → T) (constant : X → B)
  {a b : NormalizedMap (λ x → pre (unit x)) constant}
  (comparison : a ≡ b) (operator : Op.Operators (λ x → pre (unit x)) constant b) where
  module Before = Construction (λ x → pre (unit x)) constant comparison operator
  module After = Construction unit constant
    (cong (strictPrecomposeNormalized unit pre constant) comparison)
    (strictPrecomposeOperators unit pre constant b operator)

  inputPrecompose : strictPrecomposeOperators unit pre constant a Before.prepend ≡ After.prepend
  inputPrecompose = refl

  inputPath :
    Path
      (PathP (λ i → Op.Operators unit constant
        (strictPrecomposeNormalized unit pre constant (comparison i)))
        After.prepend (strictPrecomposeOperators unit pre constant b operator))
      (λ i → strictPrecomposeOperators unit pre constant (comparison i) (Before.path i))
      After.path
  inputPath = refl
