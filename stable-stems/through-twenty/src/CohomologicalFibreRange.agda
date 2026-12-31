{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CohomologicalFibreRange where

-- A single acyclicity comparison controls all lower spherical
-- degrees of a simply connected fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import SixFibreDetection using (All; detect)
open import FibreCohomology using (down)
import SixFibre

abstract
  below : (X : Pointed₀) (n k : ℕ) → All X (k + n) → All X n
  below X n zero h = h
  below X n (suc k) h = below X n k (λ A → down A (k + n) (h A))

module At {A B : Pointed₀} (f : A →∙ B) (m : ℕ)
  (c : isConnected 3 (typ (π'LES.fib f))) (h : All (π'LES.fib f) m) where
  private module L = π'LES f

  abstract
    gap : (n k : ℕ) → k + suc n ≡ m → isContr (π' (suc n) L.fib)
    gap n k p = detect n L.fib c (below L.fib (suc n) k (subst (All L.fib) (sym p) h))

    comparison : (n k : ℕ) → k + suc (suc n) ≡ m → isEquiv (fst (π'∘∙Hom (suc n) f))
    comparison n k p = SixFibre.Along.inclusion f n
      (detect n L.fib c (λ A → down A (suc n)
        (below L.fib (suc (suc n)) k (subst (All L.fib) (sym p) h) A)))
      (gap (suc n) k p)
