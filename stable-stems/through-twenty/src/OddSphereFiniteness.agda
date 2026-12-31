{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddSphereFiniteness where

-- For every odd sphere Sⁿ with n ≥ 3 and every q > n,
-- π_q(Sⁿ) is a finite set. The outer induction is on the sphere.
-- At each sphere we use the lower degrees to get finite generation,
-- then the previous sphere to obtain a positive exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; isEvenT)
open import Cubical.Data.Nat.Order using (¬-<-zero; pred-≤-pred)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import StableStems.Range using (module Stem)
open import GeneratedFrames using (Generated)
open import BoundedSuspension using (Bounded; Divisor; along)
import BoundedSuspension as Suspension
import ThirdSphereExponent
import UnstableInduction as U
import FiniteSphere
import DivisibleExponent

Sphere : ℕ → ℕ → Group₀
Sphere g t = π'Gr (3 + (t + g)) (S₊∙ (3 + g))

Row : ℕ → Type₀
Row g = (t : ℕ) → Bounded (Sphere g t)

module At (g : ℕ) where
  module A = U.At (suc g)
  Target : ℕ → Group₀
  Target t = AbGroup→Group (A.G (suc t))

  Supply : Type₀
  Supply = (t : ℕ) → Generated (A.G (suc t)) → Bounded (Target t)

  abstract
    index : (t : ℕ) → Target t ≡ Sphere g t
    index t = cong (λ j → π'Gr j A.S) solveℕ!

    first : Bounded (Target zero)
    first = subst Bounded
      (cong₂ (λ j m → π'Gr j (S₊∙ m)) solveℕ! solveℕ!)
      (along (Stem.stabilize 1 g) (ThirdSphereExponent.At.exponent 0))

  module From (supply : Supply) where
    private
      complete : (t : ℕ) → A.Inputs (suc t) → isFinSet (fst (Target t))
      complete t a = FiniteSphere.At.criterion (suc g) (suc t) a
        (supply t (A.generated (suc t) a))

    abstract
      inputs : (t : ℕ) → A.Inputs (suc t)
      inputs zero s lt = Empty.rec (¬-<-zero (pred-≤-pred lt))
      inputs (suc t) = FiniteSphere.At.next (suc g) (suc t) (inputs t)
        (complete t (inputs t))

      generated : (t : ℕ) → Generated (A.G (suc t))
      generated t = A.generated (suc t) (inputs t)

      bounded : Row g
      bounded t = subst Bounded (index t) (supply t (generated t))

      finite : (t : ℕ) → isFinSet (fst (Sphere g t))
      finite t = subst (λ G → isFinSet (fst G)) (index t) (complete t (inputs t))

private
  abstract
    complete : (V : AbGroup ℓ-zero) → Divisor (AbGroup→Group V) → Generated V → Bounded (AbGroup→Group V)
    complete V d h = T.rec T.squash₁ (λ { (n , u) → DivisibleExponent.At.exponent V n h u }) d

  even : (j : ℕ) → isEvenT (4 + j · 2)
  even zero = tt
  even (suc j) = even j

  module Next (g : ℕ) (e : isEvenT (4 + g)) (row : Row g) where
    module N = At (2 + g) using (module A; Supply; Target; first)

    abstract
      arithmetic : (t : ℕ) → 6 + (t + g) ≡ suc ((2 + t) + suc (2 + g))
      arithmetic t = solveℕ!

      divisor : (t : ℕ) → Divisor (N.Target (suc t))
      divisor t = subst Divisor (cong (λ j → π'Gr j N.A.S) (arithmetic t))
        (Suspension.At.divisor t g e (row t) (row (suc t)))

      supply : N.Supply
      supply zero = λ _ → N.first
      supply (suc t) = complete (N.A.G (2 + t)) (divisor t)

abstract
  supply : (j : ℕ) → At.Supply (j · 2)
  supply zero = λ t _ → subst Bounded (sym (At.index 0 t))
    (subst Bounded (cong (λ i → π'Gr i (S₊∙ 3)) solveℕ!)
      (ThirdSphereExponent.At.exponent t))
  supply (suc j) = Next.supply (j · 2) (even j) (At.From.bounded (j · 2) (supply j))

module Odd (j : ℕ) where
  open At.From (j · 2) (supply j) public
