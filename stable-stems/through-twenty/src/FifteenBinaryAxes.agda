{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenBinaryAxes where

-- The seventh and ninth spheres in stem fifteen carry the same
-- elementary summands. Only the length of one cycle changes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (period; both)
open import RelativeMultiple using (Killed)
open import SplitKernel using (Klein)
open IsGroupHom

Odd = C 3 ⊕ C 5
Three = Klein ⊕ C 2
Z = C 8 ⊕ Three
Y = C 16 ⊕ Three

all : Fin 64 ≃ fst Z
all = compEquiv (invEquiv (factorEquiv {8} {8}))
  (≃-× (idEquiv _) (compEquiv (invEquiv (factorEquiv {4} {2}))
    (≃-× (invEquiv (factorEquiv {2} {2})) (idEquiv _))))

private
  module O = GroupStr (snd Odd)
  abstract
    odd : Killed 15 Odd
    odd = both {C 3} {C 5} 15 (period 2 5) (period 4 3)

    zero-odd : (r : ℕ) (u : fst Odd) → Period (2 ^ r) Odd u → u ≡ O.1g
    zero-odd zero u t = sym (O.·IdR u) ∙ t
    zero-odd (suc r) u t = zero-odd r u (sym (snd (inverse 15 2 8 1 refl) Odd _ (odd _))
      ∙ cong (pos 8 ℤ[ Odd ]·_) (sym (multiply Odd u 2 (2 ^ r)) ∙ t) ∙ rUnitℤ· Odd _)

abstract
  eight : Killed 8 Z
  eight = both {C 8} {Three} 8 (period 7 1) (both {Klein} {C 2} 8
    (both {C 2} {C 2} 8 (period 1 4) (period 1 4)) (period 1 4))

  sixteen : Killed 16 Y
  sixteen = both {C 16} {Three} 16 (period 15 1) (both {Klein} {C 2} 16
    (both {C 2} {C 2} 16 (period 1 8) (period 1 8)) (period 1 8))

module At {G : Group₀} (D : Group₀) (e : GroupEquiv (Klein ⊕ ((D ⊕ C 2) ⊕ Odd)) G) where
  private
    j : GroupHom (D ⊕ Three) (Klein ⊕ ((D ⊕ C 2) ⊕ Odd))
    j = (λ { (v , t , x) → t , (v , x) , O.1g }) , makeIsGroupHom (λ _ _ → refl)
    p : GroupHom (Klein ⊕ ((D ⊕ C 2) ⊕ Odd)) Odd
    p = (λ u → snd (snd u)) , makeIsGroupHom (λ _ _ → refl)
    proj = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) p

  binary = compGroupHom j (GroupEquiv→GroupHom e)

  abstract
    mono : isMono binary
    mono {x} {y} q = cong (λ { (t , (v , b) , _) → v , t , b })
      (sym (retEq (fst e) (fst j x)) ∙ cong (invEq (fst e)) q ∙ retEq (fst e) (fst j y))

    cover : (r : ℕ) (x : fst G) → Period (2 ^ r) G x →
      Σ[ v ∈ fst (D ⊕ Three) ] fst binary v ≡ x
    cover r x t = let a , (b , c) , d = invEq (fst e) x in
      (b , a , c) , cong (λ u → fst (fst e) (a , (b , c) , u))
        (sym (zero-odd r d (send {n = 2 ^ r} proj x t))) ∙ secEq (fst e) x
