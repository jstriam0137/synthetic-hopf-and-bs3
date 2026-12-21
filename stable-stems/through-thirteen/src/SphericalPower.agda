{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalPower where

-- On a sphere the actual total square has just one coefficient.
-- Keep simultaneous paths in the space of maps, so the resulting
-- evaluation and cancellation work with arbitrary projective parameters.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.CoefficientTrivialization using (module MapsToTruncated)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CupArithmetic
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

K = EM ℤ/2
o : (n : ℕ) → K n
o = 0ₖ
V : ℕ → Type₀
V n = K ˣ n

trim : (d n : ℕ) → V (d + n) → V n
trim zero n v = v
trim (suc d) n v = trim d n (fst v)

pad : (d n : ℕ) → V n → V (d + n)
pad zero n v = v
pad (suc d) n v = raise-total (d + n) (pad d n v)

iterate : (d n : ℕ) → K n → K 1 → K (d + n)
iterate zero n x t = x
iterate (suc d) n x t = mul 1 (d + n) t (iterate d n x t)

abstract
  high : (d n : ℕ) (f : S₊ n → K (suc (d + n))) → T.∥ ((s : S₊ n) → f s ≡ o _) ∥₁
  high d n f = Dim.sphere n _ λ s → isConnectedPath (suc n)
    (isConnectedSubtr (2 + n) d (subst (λ j → isConnected j (K (suc (d + n))))
      (sym (+-suc d (1 + n) ∙ cong suc (+-suc d n))) (isConnectedEM _))) (f s) (o _)

  reduce : (d n : ℕ) (v : S₊ n → V (d + n)) →
    T.∥ ((s : S₊ n) → v s ≡ pad d n (trim d n (v s))) ∥₁
  reduce zero n v = T.∣ (λ _ → refl) ∣₁
  reduce (suc d) n v = T.map2 (λ p q s i → p s i , q s i)
    (reduce d n (λ s → fst (v s))) (high d n (λ s → snd (v s)))

  evaluate : (d n : ℕ) (x : K n) (t : K 1) →
    decode (d + n) (pad d n (constant-vector n x)) t ≡ iterate d n x t
  evaluate zero n = decode-constant n
  evaluate (suc d) n x t = decode-raise-total (d + n) (pad d n (constant-vector n x)) t
    ∙ cong (mul 1 (d + n) t) (evaluate d n x t)

  level : (n : ℕ) → isOfHLevel (2 + n) (V n)
  level zero = hLevelEM ℤ/2 0
  level (suc n) = isOfHLevel× (3 + n) (isOfHLevelSuc _ (level n)) (hLevelEM ℤ/2 _)

  bottom : (x : K 10) → trim 10 10 (coefficients 10 x) ≡ constant-vector 10 x
  bottom x i = low i , middle i
    where
    low : trim 11 9 (coefficients 10 x) ≡ zero-vector 9
    low = MapsToTruncated.Nullhomotopy.homotopy 10 (EM∙ ℤ/2 10) (isConnectedEM 10)
      (V 9 , zero-vector 9) (level 9)
      ((λ z → trim 11 9 (coefficients 10 z)) , cong (trim 11 9) (coefficients-zero 10)) x
    middle : snd (trim 10 10 (coefficients 10 x)) ≡ x
    middle = sym (transportRefl (snd (trim 10 10 (coefficients 10 x))))
      ∙ sym (coefficient-below 20 (coefficients 10 x) 10 (10 , refl)) ∙ C-identity 10 x

  spherical : (b : S₊ 10 → K 10) →
    T.∥ ((s : S₊ 10) (t : K 1) → power 10 (b s) t ≡ iterate 10 10 (b s) t) ∥₁
  spherical b = T.map (λ h s t → sym (coefficients-power 10 (b s) t)
    ∙ cong (λ v → decode 20 v t) (h s ∙ cong (pad 10 10) (bottom (b s)))
    ∙ evaluate 10 10 (b s) t) (reduce 10 10 (λ s → coefficients 10 (b s)))
