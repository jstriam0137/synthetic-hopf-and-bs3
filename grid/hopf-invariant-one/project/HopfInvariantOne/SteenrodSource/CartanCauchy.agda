{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CartanCauchy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Data.FinData.DepFinVec
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (inverse-presentation)
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientCauchy
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientCartan
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.SquareCoefficients

open PlusBis

abstract
  -- This is the source's literal finite sum, rather than a multiplication
  -- merely transported through the projective coefficient isomorphism.
  convolution-source : (f g : Series) (k : ℕ)
    → convolution f g k
      ≡ sum {A = EM ℤ/2} (λ {n} → _+ₖ_ {G = ℤ/2} {n = n}) ⌣ₖ₂' f g k
  convolution-source f g k =
    cong (λ mult → sum {A = EM ℤ/2} (λ {n} → _+ₖ_ {G = ℤ/2} {n = n}) mult f g k)
      (funExt λ n → funExt λ m → funExt λ a → funExt λ b → mul-source n m a b)

  bounded-product-presentation : (n m : ℕ)
    (f : ΠDepFinVec (EM∙ ℤ/2) n) (g : ΠDepFinVec (EM∙ ℤ/2) m)
    → product-vector n m (Iso.fun (ΠDepFinVec≅× n (EM∙ ℤ/2)) f)
                          (Iso.fun (ΠDepFinVec≅× m (EM∙ ℤ/2)) g)
      ≡ Iso.fun (ΠDepFinVec≅× (n + m) (EM∙ ℤ/2)) (⌣ΠDepFinVec n m f g)
  bounded-product-presentation n m f g = coefficient-ext (n + m) _ _ λ k →
    product-vector-Cauchy n m _ _ k
    ∙ cong₂ (λ u v → convolution u v k)
        (funExt (sequence-presentation n f)) (funExt (sequence-presentation m g))
    ∙ convolution-source (fst f) (fst g) k
    ∙ sym (sequence-presentation (n + m) (⌣ΠDepFinVec n m f g) k)

  decode-bounded-presentation : (n : ℕ) (f : ΠDepFinVec (EM∙ ℤ/2) n) (t : EM ℤ/2 1)
    → decode n (Iso.fun (ΠDepFinVec≅× n (EM∙ ℤ/2)) f) t
      ≡ Iso.inv (RP→EM-ℤ/2-CharacIso' n) f t
  decode-bounded-presentation n f t = decode-source n _ t
    ∙ sym (funExt⁻ (inverse-presentation n f) t)

  -- The exact multiplicativity statement left unfinished in the original
  -- source Base.agda, now proved from the independently defined Horner
  -- product and its explicit Cauchy identification.
  bounded-decode-multiplicative : (n m : ℕ)
    (f : ΠDepFinVec (EM∙ ℤ/2) n) (g : ΠDepFinVec (EM∙ ℤ/2) m) (t : EM ℤ/2 1)
    → ⌣ₖ₂' n m (Iso.inv (RP→EM-ℤ/2-CharacIso' n) f t)
                 (Iso.inv (RP→EM-ℤ/2-CharacIso' m) g t)
      ≡ Iso.inv (RP→EM-ℤ/2-CharacIso' (n + m)) (⌣ΠDepFinVec n m f g) t
  bounded-decode-multiplicative n m f g t =
    sym (mul-source n m _ _)
    ∙ cong₂ (mul n m) (sym (decode-bounded-presentation n f t))
                       (sym (decode-bounded-presentation m g t))
    ∙ sym (decode-product-vector n m _ _ t)
    ∙ cong (λ v → decode (n + m) v t) (bounded-product-presentation n m f g)
    ∙ decode-bounded-presentation (n + m) (⌣ΠDepFinVec n m f g) t

  coefficient-Cartan-Cauchy : (n m : ℕ) (a : EM ℤ/2 n) (b : EM ℤ/2 m) (k : ℕ)
    → coefficient (double (n + m)) (coefficients (n + m) (mul n m a b)) k
      ≡ convolution (coefficient (double n) (coefficients n a))
                    (coefficient (double m) (coefficients m b)) k
  coefficient-Cartan-Cauchy n m a b k =
    cong (λ v → coefficient (double (n + m)) v k) (coefficient-Cartan-recursive n m a b)
    ∙ coefficient-degree (cartan-degree-plus n m)
        (product-vector (double n) (double m) (coefficients n a) (coefficients m b)) k
    ∙ product-vector-Cauchy (double n) (double m) (coefficients n a) (coefficients m b) k

  -- The extracted actual square at total coefficient degree i+(n+m).
  -- The further removal of the n,m zero prefixes gives the conventional
  -- i+1-term square-index formula; that reindexing is not hidden here.
  Sq-Cartan-total-coefficients : (n m i : ℕ) (p : i ≤ n + m)
    (a : EM ℤ/2 n) (b : EM ℤ/2 m)
    → Sq (n + m) i p (mul n m a b)
      ≡ convolution (coefficient (double n) (coefficients n a))
                    (coefficient (double m) (coefficients m b)) (i +' (n + m))
  Sq-Cartan-total-coefficients n m i p a b =
    coefficients-square (n + m) i p (mul n m a b)
    ∙ sym (coefficient-below (double (n + m)) (coefficients (n + m) (mul n m a b))
        (i +' (n + m)) (SqIneq (n + m) i p))
    ∙ coefficient-Cartan-Cauchy n m a b (i +' (n + m))
