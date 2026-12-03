{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberBottomGenerator where

-- A nonconstant bottom-degree class on a two-cell cone restricts to
-- the specified fundamental class, already as a pointed map. This uses
-- the truncation level of loops on K(F₂,N) for the top-cell ambiguity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereElim)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (HⁿSⁿ-raw≃G; gen-HⁿSⁿ-raw↦1)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
import HopfInvariantOne.Geometry.FunctionalCofiberOperation as Operation

module Sphere (k : ℕ) where
  module P = Parity.Sphere k
  open P using (N; X; E; module I)
  private
    e = HⁿSⁿ-raw≃G ℤ/2 N
    gen = gen-HⁿSⁿ-raw↦1 ℤ/2Ring N
    c = const∙ X E
    z≠o : ¬ (e .fst c ≡ fone)
    z≠o p = P.fundamental-nonzero (cong ST.∣_∣₂ (isoFunInjective (equivToIso e) _ _ (gen ∙ sym p)))
    other-zero : (z : Fin 2) → ¬ (z ≡ fone) → z ≡ fzero
    other-zero = ℤ/2-elim (λ _ → refl) (λ no-one → Empty.rec (no-one refl))
    other-one : (z : Fin 2) → ¬ (z ≡ fzero) → z ≡ fone
    other-one = ℤ/2-elim (λ no-zero → Empty.rec (no-zero refl)) (λ _ → refl)

  nonnull-is-generator : (g : X →∙ E) → ¬ (g ≡ c) → g ≡ I.fundamental
  nonnull-is-generator g nz = isoFunInjective (equivToIso e) _ _
    (other-one _ (λ z → nz (isoFunInjective (equivToIso e) _ _ (z ∙ sym (other-zero _ z≠o)))) ∙ sym gen)

  module Cone (a : ℕ) (above : N ≤ suc a) (f : S₊∙ (suc a) →∙ X)
    (z : PointedArrow.Cofiber f →∙ E) where
    module Q = PointedArrow f
    module O = Operation.Cone (f .fst) (z .fst) (λ x → x)
    restriction = z ∘∙ Q.quotient

    private
      raise : {A : Type₀} {n m : ℕ} → n ≤ m → isOfHLevel n A → isOfHLevel m A
      raise (r , h) tr = subst (λ n → isOfHLevel n _) h (isOfHLevelPlus r tr)

      extends-null : restriction ≡ c → ((u : typ Q.Cofiber) → z .fst u ≡ O.k₀)
      extends-null p = H.Constant.cone-null (t , sphereElim a (λ x → raise above
        (isOfHLevelPath' N (isOfHLevelPath' (suc N) (hLevelEM ℤ/2 N) _ _) _ _)) refl)
        where
        module H = O.Null (λ b → (λ i → p i .fst b) ∙ sym (z .snd))
        t = H.operation (O.lifted (pt (S₊∙ (suc a))))

    bottom-generator : ¬ ((u : typ Q.Cofiber) → z .fst u ≡ O.k₀) → restriction ≡ I.fundamental
    bottom-generator nz = nonnull-is-generator restriction (λ p → nz (extends-null p))
