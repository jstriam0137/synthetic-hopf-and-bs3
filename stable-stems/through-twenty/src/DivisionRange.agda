{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DivisionRange where

-- A cohomological comparison has one extra degree of reach
-- for divisibility, if the previous homomorphism reflects zero
-- on the elements of order dividing m.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Functions.Embedding using (isEmbedding)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import FibreCohomology using (fibre; pull)
open import LoopDetection using (Mod; Killed)
open import RelativeMultiple using (Divisible)
open import ThreeByThree using (Reflects)
import DivisibleExtension
import MultipleDetection

abstract
  along : (m : ℕ) {G H : Group₀} → GroupEquiv G H → Divisible m G → Divisible m H
  along m e = DivisibleExtension.quotient m (GroupEquiv→GroupHom e)
    (λ x → T.∣ invEq (fst e) x , secEq (fst e) x ∣₁)

module At (m n : ℕ) {A B : Pointed₀} (f : A →∙ B) where
  module Q = π'LES f
  module D = DivisibleExtension.At m (Q.A→B (4 + n)) (Q.B→fib (3 + n))
    (Q.fib→A (3 + n)) (Q.A→B (3 + n)) (π'-comm (3 + n) {A = B})
    (Q.Ker-B→fib⊂Im-A→B (3 + n)) (Q.Im-B→fib⊂Ker-fib→A (3 + n))
    (Q.Ker-fib→A⊂Im-B→fib (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))

  Test : Type₁
  Test = (H : AbGroup ℓ-zero) → Killed m (AbGroup→Group H) →
    isEmbedding (pull (fst f) (EM H (5 + n)))

  module With (connected : isConnected 4 (typ Q.fib)) where
    module V = MultipleDetection.By.On m Q.fib connected

    abstract
      from-fibre : Mod m Q.fib (4 + n) → Reflects m (Q.A→B (3 + n)) →
        Divisible m (π'Gr (4 + n) A) → Divisible m (π'Gr (4 + n) B)
      from-fibre h u v = D.divide v (V.L.At.divide (suc n) (V.vanishing (suc n) h)) u

      from-test : isConnected 3 (typ B) → Test → Reflects m (Q.A→B (3 + n)) →
        Divisible m (π'Gr (4 + n) A) → Divisible m (π'Gr (4 + n) B)
      from-test c t = from-fibre (λ H k → fibre (fst f) c H (4 + n) (t H k) (pt B))
