{-# OPTIONS --safe --cubical --guardedness #-}
module SmallTorsion where

-- Among the first n + 1 powers of an element, a repeated label yields
-- a positive period at most n. We only need a bound on these powers.
-- The group need not be abelian and equality need not be decidable.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_) renaming (_·_ to _·ℕ_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (pos+)
open import Cubical.Data.Fin.Base using (Fin; fsuc; finj; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; Labels)
open import StemThree.TwoPrimaryReadout using (multiply)

module Powers (G : Group₀) (x : fst G) where
  open GroupStr (snd G)

  power : ℕ → fst G
  power n = pos n ℤ[ G ]· x

  Period : ℕ → Type₀
  Period n = power n ≡ 1g

  ShortPeriod : ℕ → Type₀
  ShortPeriod n = Σ[ k ∈ Fin n ] Period (suc (fst k))

  private
    collision : (n : ℕ) (i j : Fin (suc n)) → ¬ i ≡ j
      → power (fst i) ≡ power (fst j) → ShortPeriod n
    collision n (0 , _) (0 , _) ne p = Empty.rec (ne (toℕ-injective {k = suc n} refl))
    collision n (0 , _) (suc j , q) _ p = (j , q) , sym p
    collision n (suc i , q) (0 , _) _ p = (i , q) , p
    collision (suc n) (suc i , q) (suc j , r) ne p =
      let k , e = collision n (i , q) (j , r)
            (λ s → ne (cong (fsuc {k = suc n}) s)) (GroupTheory.·CancelL G x p)
      in finj {k = n} k , e

  abstract
    short-period : (n : ℕ) → Labels {l = suc n} n (λ i → power (fst i)) → ShortPeriod n
    short-period n (label , sound) =
      let i , j , ne , p = pigeonhole-special {n = n} label
      in collision n i j ne (sound i j p)

    bounded-period : (n : ℕ) → Bound n (fst G) → T.∥ ShortPeriod n ∥₁
    bounded-period n b = T.map (short-period n) (b (suc n) (λ i → power (fst i)))

    multiple : (a b : ℕ) → Period b → Period (a ·ℕ b)
    multiple a b p = multiply G x a b ∙ cong (pos a ℤ[ G ]·_) p ∙ rUnitℤ· G (pos a)

    difference : (a b : ℕ) → Period (a + b) → Period b → Period a
    difference a b q p = sym (·IdR _) ∙ cong (power a ·_) (sym p)
      ∙ sym (distrℤ· G x (pos a) (pos b)) ∙ cong (_ℤ[ G ]· x) (sym (pos+ a b)) ∙ q

    -- Every possible period from 1 to 6 divides 60.
    sixty : Bound 6 (fst G) → Period 60
    sixty b = T.rec (is-set _ _) divide (bounded-period 6 b)
      where
      divide : ShortPeriod 6 → Period 60
      divide ((0 , _) , p) = multiple 60 1 p
      divide ((1 , _) , p) = multiple 30 2 p
      divide ((2 , _) , p) = multiple 20 3 p
      divide ((3 , _) , p) = multiple 15 4 p
      divide ((4 , _) , p) = multiple 12 5 p
      divide ((5 , _) , p) = multiple 10 6 p

-- Use 3 = 7 · 9 − 60 and 12 = 60 − 2 · 24.
abstract
  nine-to-three : (G : Group₀) → Bound 6 (fst G) → (x : fst G)
    → pos 9 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → pos 3 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
  nine-to-three G b x p = difference 3 60 (multiple 7 9 p) (sixty b)
    where open Powers G x

  twenty-four-to-twelve : (G : Group₀) → Bound 6 (fst G) → (x : fst G)
    → pos 24 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → pos 12 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
  twenty-four-to-twelve G b x p = difference 12 48 (sixty b) (multiple 2 24 p)
    where open Powers G x
