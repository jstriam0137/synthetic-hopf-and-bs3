{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEleven where

-- A basis of the kernel of H₁₂ in the four fixed stable coordinates.
-- The first coordinate with nonzero Hopf image is eliminated.

open import Cubical.Foundations.Prelude

private module BinaryPreimage where
  -- For 0 → X → Y → C₂ → 0, transport the kernel chart back to X.
  -- The resulting coordinate formula describes the original injection.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import BinaryRowReduction using (Bit; one; Add; Cut)
  import ExactChartUnder
  open IsGroupHom

  module At {X Y Z K : Group₀} (i : GroupHom X Y) (p : GroupHom Y Z)
    (mono : isInjective i) (vanish : (x : fst X) → isInKer p (fst i x))
    (exact : (y : fst Y) → isInKer p y → isInIm i y)
    (onto : isSurjective p)
    (e : GroupEquiv (Add K) Y) (d : GroupEquiv Bit Z) (cut : Cut K) where
    private
      back = GroupEquiv→GroupHom (invGroupEquiv d)
      q = compGroupHom p back

      abstract
        trivial : (x : fst X) → isInKer q (fst i x)
        trivial x = cong (fst back) (vanish x) ∙ pres1 (snd back)

        lift-zero : (y : fst Y) → isInKer q y → isInIm i y
        lift-zero y t = exact y (sym (secEq (fst d) _) ∙ cong (fst (fst d)) t ∙ pres1 (snd d))

      module U = ExactChartUnder.Under i q mono trivial lift-zero e
      abstract
        hit : isInIm U.read one
        hit = T.map (λ { (v , t) → invEq (fst e) v ,
          cong (fst q) (secEq (fst e) v) ∙ cong (fst back) t ∙ retEq (fst d) one })
          (onto (fst (fst d) one))

      kernel = cut U.read hit

    chart : GroupEquiv K X
    chart = compGroupEquiv kernel U.chart

    include : fst K → fst (Add K)
    include x = fst (fst (fst kernel) x)

    abstract
      reads : (x : fst K) → fst i (fst (fst chart) x) ≡ fst (fst e) (include x)
      reads x = U.marked (fst (fst kernel) x)

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import BinaryFlagChart using (Four; Triple)
open import BinaryRowReduction using (four)
open import SeventeenTwelve
open import MarkedSixth using (sixth-stem)

private
  module Pick = BinaryPreimage.At E₁₁ H₁₂ injective Eleven.suspends Eleven.exact onto
    twenty-nine-twelve (sixth-stem 13) four

twenty-eight-eleven : GroupEquiv Triple A₁₁
twenty-eight-eleven = Pick.chart

include : fst Triple → fst Four
include = Pick.include

abstract
  suspends-eleven : (x : fst Triple) →
    fst E₁₁ (fst (fst twenty-eight-eleven) x) ≡ fst (fst twenty-nine-twelve) (include x)
  suspends-eleven = Pick.reads
