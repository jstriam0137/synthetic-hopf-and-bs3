{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DoubleImageDivision where

-- Dividing the double-suspension image suffices if the preceding
-- source is torsion-free and the boundary group is divisible.
-- A further suspension can be used to test the first condition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import StemSeven.TorsionTransfer using (Comm)
open import PrimaryVanishing using (Free)
open import RelativeMultiple using (Divisible)
open import MultipleLift using (Divides)
import DoubleUnit
import ModuloImage

module At (X : Pointed₀) (n p : ℕ) where
  module A = DoubleUnit.On X
  module L = A.At (2 + n)
  module Q = π'LES A.j
  G = π'Gr (2 + n) X
  H = π'Gr (4 + n) A.R
  Previous = Free p (π'Gr (1 + n) X)
  Boundary = Divisible p (π'Gr (1 + n) Q.fib)

  module Via {V : Group₀} (c : Comm V) (r : GroupHom H V) where
    module M = ModuloImage.At p {H = V} c
    private
      module P = M.Exact (Q.A→B (2 + n)) (Q.B→fib (1 + n)) (Q.fib→A (1 + n)) (Q.A→B (1 + n))
        (Q.Ker-B→fib⊂Im-A→B (1 + n)) (Q.Im-B→fib⊂Ker-fib→A (1 + n))
        (Q.Ker-fib→A⊂Im-B→fib (1 + n)) (Q.Im-fib→A⊂Ker-A→B (1 + n)) (compGroupHom L.h r)
    abstract
      divide : Previous → Boundary → ((x : fst G) → M.D.Has (fst r (fst L.E x))) →
        (y : fst H) → M.D.Has (fst r y)
      divide h d a y = subst M.D.Has (cong (fst r) (Iso.ret (fst L.e) y))
        (P.divide (λ x → subst M.D.Has
          (cong (fst r) (sym (Iso.ret (fst L.e) _) ∙ cong (fst L.h) (L.down x))) (a x))
          d (λ x e _ → h x e) (Iso.fun (fst L.e) y))

  abstract
    test : {V : Group₀} (c : Comm V) (r : GroupHom H V) → Divides p r →
      Previous → Boundary → ((x : fst G) → ModuloImage.At.D.Has p {H = V} c (fst r (fst L.E x))) →
      Divisible p H
    test c r t h d a y = T.rec T.squash₁ (λ { (v , e) →
      T.map (λ { (x , q , _) → x , q }) (t y v e) }) (Via.divide c r h d a y)
