{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesWordClasses where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Nat.Properties using (module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws

-- The first three integral word coordinates for spheres of dimension ≥ 2.
module At (d : ℕ) where
  private
    n = 2 + d
    q = n +' n
    m = n +' q

  Words = J.James (S₊∙ n)

  private
    S = S₊ n
    u : S → coHomK n
    u = ∣_∣ₕ

  -- Integral classes on actual reduced words.  Inserting the basepoint
  -- contributes zero in both recursions.
  linear : Words → coHomK n
  linear J.[] = 0ₖ n
  linear (x J.∷ xs) = u x +ₖ linear xs
  linear (J.unit xs i) = lUnitₖ n (linear xs) (~ i)

  quadratic : Words → coHomK q
  quadratic J.[] = 0ₖ q
  quadratic (x J.∷ xs) = (u x ⌣ₖ linear xs) +ₖ quadratic xs
  quadratic (J.unit xs i) = (sym (lUnitₖ q (quadratic xs)) ∙ cong (_+ₖ quadratic xs)
    (sym (0ₖ-⌣ₖ n n (linear xs)))) i

  cubic : Words → coHomK m
  cubic J.[] = 0ₖ m
  cubic (x J.∷ xs) = (u x ⌣ₖ quadratic xs) +ₖ cubic xs
  cubic (J.unit xs i) = (sym (lUnitₖ m (cubic xs)) ∙ cong (_+ₖ cubic xs)
    (sym (0ₖ-⌣ₖ n q (quadratic xs)))) i

  one : (x : S) → linear (x J.∷ J.[]) ≡ u x
  one x = rUnitₖ n _

  private
    oneQ : (z : S) → quadratic (z J.∷ J.[]) ≡ 0ₖ q
    oneQ z = rUnitₖ q _ ∙ ⌣ₖ-0ₖ n n (u z)
  two : (y z : S) → quadratic (y J.∷ z J.∷ J.[]) ≡ u y ⌣ₖ u z
  two y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (one z)) (oneQ z) ∙ rUnitₖ q _

  Three = S × (S × S)
  word₃ : Three → Words
  word₃ (x , y , z) = x J.∷ y J.∷ z J.∷ J.[]
