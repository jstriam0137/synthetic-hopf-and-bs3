{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableHopf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.S1 using (isGroupoidS¹)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'Gr≅πGr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.Pi3S2 using
  (TotalHopf→∙S²; IsoFiberTotalHopfS¹∙≡; πS³≅πTotalHopf)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)

-- The circle has no higher groups.
private
  loops : (n : ℕ) → isProp (typ ((Ω^ (2 + n)) (S₊∙ 1)))
  loops zero = isGroupoidS¹ _ _ _ _
  loops (suc n) = isProp→isSet (loops n) _ _

abstract
  circle : (n : ℕ) → isContr (π' (2 + n) (S₊∙ 1))
  circle n = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr (suc n) (S₊∙ 1)))
    (ST.∣ refl ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) (λ p → cong ST.∣_∣₂ (loops n refl p)))

private
  module L = π'LES TotalHopf→∙S²
  trivial : (n : ℕ) → isContr (π' (2 + n) L.fib)
  trivial n = subst (λ X → isContr (π' (2 + n) X)) (sym IsoFiberTotalHopfS¹∙≡) (circle n)

abstract
  -- In every degree at least three, transport from the three-sphere
  -- to the total Hopf space and then project to the two-sphere.
  hopf : (n : ℕ) → GroupEquiv (π'Gr (2 + n) (S₊∙ 3)) (π'Gr (2 + n) (S₊∙ 2))
  hopf n = let h = L.A→B (2 + n) in compGroupEquiv (πS³≅πTotalHopf (2 + n))
    ((fst h , SES→isEquiv
      (isContr→≡UnitGroup {G = π'Gr (2 + n) L.fib} (trivial (suc n)))
      (isContr→≡UnitGroup {G = π'Gr (suc n) L.fib} (trivial n))
      (L.fib→A (2 + n)) h (L.B→fib (suc n))
      (L.Ker-A→B⊂Im-fib→A (2 + n)) (L.Ker-B→fib⊂Im-A→B (suc n))) , snd h)

-- Dually, if two successive homotopy groups of the total space
-- vanish, the connecting homomorphism is an isomorphism.
module Boundary {A B : Pointed₀} (p : A →∙ B) (n : ℕ) where
  private module Q = π'LES p

  abstract
    boundary : isContr (π' (2 + n) A) → isContr (π' (suc n) A)
      → GroupEquiv (π'Gr (suc n) B) (π'Gr n Q.fib)
    boundary c d = (fst (Q.B→fib n) , SES→isEquiv
        (isContr→≡UnitGroup {G = π'Gr (suc n) A} c)
        (isContr→≡UnitGroup {G = π'Gr n A} d)
        (Q.A→B (suc n)) (Q.B→fib n) (Q.fib→A n)
        (Q.Ker-B→fib⊂Im-A→B n) (Q.Ker-fib→A⊂Im-B→fib n)) , snd (Q.B→fib n)

    boundary-β : (c : isContr (π' (2 + n) A)) (d : isContr (π' (suc n) A)) →
      fst (fst (boundary c d)) ≡ fst (Q.B→fib n)
    boundary-β c d = refl
