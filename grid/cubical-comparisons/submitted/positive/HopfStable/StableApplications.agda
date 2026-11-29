{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.StableApplications where

-- Complex: unconditional compatible generators and exact order two in
-- every stable stage. Quaternionic: exact order 24 in every stable stage
-- conditional on the explicitly named geometric Order24Inputs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Fin.Literals
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.S1 using (S¹; base; _·_; rotIsEquiv)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HopfStable.QuaternionicOrder
import HopfStable.ComplexGenerator as Generator
import HopfStable.StableTowers as Towers
import HopfStable.QuaternionicObligations as Obligations
import BrunerieDiagnostic.CircleControl as OriginalCircle

private
  exact-order-two : (G : Group₀) (x : fst G)
    → ¬ (x ≡ GroupStr.1g (snd G))
    → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)
    → HasExactOrder G 2 x
  HasExactOrder.positive (exact-order-two G x nonzero double) = tt
  HasExactOrder.annihilates (exact-order-two G x nonzero double) =
    pow-two G x ∙ double
  HasExactOrder.minimal (exact-order-two G x nonzero double) (zero , _) p = refl
  HasExactOrder.minimal (exact-order-two G x nonzero double) (suc zero , _) p =
    Empty.rec (nonzero (sym (GroupStr.·IdR (snd G) x) ∙ p))
  HasExactOrder.minimal (exact-order-two G x nonzero double) (suc (suc n) , ())

module Complex (e : S¹) (raw : S¹ → S¹ → S¹)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Initial = Generator.Construction e raw leftAtUnit rightAtUnit
  module Tower = Towers.Complex
  module Class = Tower.Class Initial.uniform-suspended-hopf-class
  module Coordinates = Tower.Coordinates (ℤGroup/ 2) Generator.presentation

  stable-group-equivalence : (k : ℕ) → GroupEquiv (Tower.Stage k) (ℤGroup/ 2)
  stable-group-equivalence = Coordinates.coordinate

  stable-hopf-is-one : (k : ℕ)
    → equivFun (fst (stable-group-equivalence k)) (Class.class k) ≡ 1
  stable-hopf-is-one k =
    Coordinates.coordinate-of-class Initial.uniform-suspended-hopf-class k
    ∙ Initial.uniform-suspended-hopf-is-one

  base-order-two : HasExactOrder (Tower.Stage 0) 2 Initial.uniform-suspended-hopf-class
  base-order-two = exact-order-two (Tower.Stage 0) Initial.uniform-suspended-hopf-class
    Initial.uniform-suspended-hopf-is-nonzero
    Initial.uniform-suspended-hopf-double-is-zero

  stable-hopf-order-two : (k : ℕ) → HasExactOrder (Tower.Stage k) 2 (Class.class k)
  stable-hopf-order-two = Class.order-persists 2 base-order-two

  compatible-coordinates : (k : ℕ) (x : fst (Tower.Stage k))
    → equivFun (fst (stable-group-equivalence (suc k))) (Tower.actual-suspension k x)
      ≡ equivFun (fst (stable-group-equivalence k)) x
  compatible-coordinates = Coordinates.coordinate-commutes

module ClosedComplex = Complex base _·_ (rotIsEquiv base)
  OriginalCircle.right-translation-at-base

closed-stable-hopf-order-two : (k : ℕ)
  → HasExactOrder (ClosedComplex.Tower.Stage k) 2 (ClosedComplex.Class.class k)
closed-stable-hopf-order-two = ClosedComplex.stable-hopf-order-two

module Quaternionic (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Data = Obligations.Construction e raw leftAtUnit rightAtUnit
  module Tower = Towers.Quaternionic
  module Class = Tower.Class Data.Q.suspended-hopf-class

  module Completion (inputs : Data.Order24Inputs) where
    module Initial = Data.Completion inputs

    stable-hopf-order24 : (k : ℕ)
      → HasExactOrder (Tower.Stage k) 24 (Class.class k)
    stable-hopf-order24 = Class.order-persists 24 Initial.suspended-hopf-order24
