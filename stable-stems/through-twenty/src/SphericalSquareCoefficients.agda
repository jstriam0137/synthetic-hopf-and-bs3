{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalSquareCoefficients where

-- Only the middle coefficient of the total Steenrod square can
-- survive on a sphere. State the calculation in degree n + n,
-- independent of the internal grading convention of SqTot.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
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
open import HopfInvariantOne.SteenrodSource.CoefficientTransport using (decode-degree; projection-degree)
open import SphericalPower using (K; V; trim; pad; iterate; reduce; evaluate; level)
open PlusBis using (+'≡+)

private
  abstract
    drop-zero : (d n : ℕ) → trim d n (zero-vector (d + n)) ≡ zero-vector n
    drop-zero zero n = refl
    drop-zero (suc d) n = drop-zero d n

    last : (d n : ℕ) (v : V (d + n)) →
      lastˣ K n (trim d n v) ≡ projˣ K (d + n) n (d , refl) v
    last zero n v = sym (transportRefl _)
    last (suc d) n v = last d n (fst v)

module At (i : ℕ) where
  n = suc i
  m = n + n
  degree = +'≡+ n n
  square : K n → K 1 → K m
  square x t = subst K degree (power n x t)

  private
    vector : K n → V m
    vector x = subst V degree (coefficients n x)
    low : K n → V i
    low x = fst (trim n n (vector x))

    abstract
      point : low (0ₖ n) ≡ zero-vector i
      point = cong (λ z → fst (trim n n (subst V degree z))) (coefficients-zero n)
        ∙ cong (λ z → fst (trim n n z)) (fromPathP (cong zero-vector degree))
        ∙ cong fst (drop-zero n n)

      clear : (x : K n) → low x ≡ zero-vector i
      clear = MapsToTruncated.Nullhomotopy.homotopy n (EM∙ ℤ/2 n) (isConnectedEM n)
        (V i , zero-vector i) (level i) (low , point)

      middle : (x : K n) → snd (trim n n (vector x)) ≡ x
      middle x = last n n (vector x)
        ∙ projection-degree degree n (n , sym degree) (n , refl) (coefficients n x)
        ∙ sym (coefficient-below (double n) (coefficients n x) n (n , sym degree))
        ∙ C-identity n x

  abstract
    bottom : (x : K n) → trim n n (vector x) ≡ constant-vector n x
    bottom x j = clear x j , middle x j

    spherical : (b : S₊ n → K n) →
      T.∥ ((s : S₊ n) (t : K 1) → square (b s) t ≡ iterate n n (b s) t) ∥₁
    spherical b = T.map (λ h s t →
      cong (subst K degree) (sym (coefficients-power n (b s) t))
      ∙ sym (decode-degree degree (coefficients n (b s)) t)
      ∙ cong (λ v → decode m v t) (h s ∙ cong (pad n n) (bottom (b s)))
      ∙ evaluate n n (b s) t) (reduce n n (λ s → vector (b s)))
