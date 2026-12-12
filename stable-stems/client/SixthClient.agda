{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import CayleyDicksonNuSquare using (ν²)
import StableStems.Sixth as S
import StableStems.SixthRange as Range

E⁵ : π' 9 (S₊∙ 3) → π' 14 (S₊∙ 8)
E⁵ x = fst (suspMapπ'Hom {A = S₊∙ 7} 12)
  (fst (suspMapπ'Hom {A = S₊∙ 6} 11)
    (fst (suspMapπ'Hom {A = S₊∙ 5} 10)
      (fst (suspMapπ'Hom {A = S₊∙ 4} 9)
        (fst (suspMapπ'Hom {A = S₊∙ 3} 8) x))))

suspension-vanishes : (x : π' 9 (S₊∙ 3)) → E⁵ x ≡ 1π' 14
suspension-vanishes = S.fifth-suspension-zero

via-eleven : (x : π' 14 (S₊∙ 8)) → T.∥ Σ[ a ∈ (S₊∙ 11 →∙ S₊∙ 8) ]
  Σ[ b ∈ (S₊∙ 14 →∙ S₊∙ 11) ] ST.∣ a ∘∙ b ∣₂ ≡ x ∥₁
via-eleven = S.factorization

at-most-two : (x : π' 14 (S₊∙ 8)) → T.∥ (x ≡ 1π' 14) ⊎ (x ≡ ST.∣ ν² ∣₂) ∥₁
at-most-two = S.two-classes

twice-zero : (x : π' 14 (S₊∙ 8)) → pos 2 ℤ[ π'Gr 13 (S₊∙ 8) ]· x ≡ 1π' 14
twice-zero = S.exponent-two

all-stages : (k : ℕ) (x : fst (Range.R.G k)) →
  pos 2 ℤ[ Range.R.G k ]· x ≡ 1π' _
all-stages = Range.At.exponent-two

module WithDetector (survives : ¬ (ST.∣ ν² ∣₂ ≡ 1π' 14 {A = S₊∙ 8})) where
  marked : GroupEquiv (ℤGroup/ 2) (π'Gr 13 (S₊∙ 8))
  marked = S.sixth-stem survives

  image-of-one : fst (fst marked) (1 , tt) ≡ ST.∣ ν² ∣₂
  image-of-one = S.sixth-stem-at-one survives

  module Higher = Range.WithDetector survives
