{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesImageDivision where

-- A map into the fibre of h can be used to divide the image
-- of any given test map in the next dimension. Only the image
-- of the comparison under that test needs to be divisible.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (Comm)
open import LoopDetection using (Mod)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (Reflects)
import MultipleDetection
import ModuloImage

module At (n p : ℕ) {A B : Pointed₀} (h : A →∙ B) where
  module F = π'LES h
  N = 4 + n
  module Via {X : Pointed₀} (j : X →∙ F.fib)
    {G : Group₀} (c : Comm G) (r : GroupHom (π'Gr N A) G) where
    module Q = π'LES j
    module I = ModuloImage.At p {H = G} c
    private
      module P = I.Exact (Q.A→B N) (Q.B→fib (3 + n))
        (Q.fib→A (3 + n)) (Q.A→B (3 + n))
        (Q.Ker-B→fib⊂Im-A→B (3 + n)) (Q.Im-B→fib⊂Ker-fib→A (3 + n))
        (Q.Ker-fib→A⊂Im-B→fib (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
        (compGroupHom (F.fib→A N) r)

    abstract
      divide : isConnected 4 (typ Q.fib) → Mod p Q.fib N →
        Reflects p (Q.A→B (3 + n)) →
        (k a b : ℕ) → a · k ≡ suc (p · b) → Killed k (π'Gr N B) →
        ((x : fst (π'Gr N X)) → I.D.Has (fst r (fst (F.fib→A N) (fst (Q.A→B N) x)))) →
        (v : fst (π'Gr N A)) → I.D.Has (fst r v)
      divide conn m detect k a b e small first =
        I.D.through (F.fib→A N) (F.A→B N) (F.Ker-A→B⊂Im-fib→A N)
          k a b e small r (P.divide first (V.L.At.divide (suc n) (V.vanishing (suc n) m)) detect)
        where module V = MultipleDetection.By.On p Q.fib conn
