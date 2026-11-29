{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.StableSuspension where

-- Actual suspension maps become group equivalences in the Freudenthal
-- range. This is independent of any calculation of the stable group.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; elim2; isSetPathImplicit)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Tactics.NatSolver using (solveℕ!)

module SurjectiveRange (n m : ℕ) (range : 1 ≤ ((m + suc m) ∸ n)) where
  suspension-surjective : isSurjective (suspMapπ'Hom {A = S₊∙ (suc m)} n)
  suspension-surjective = ST.elim (λ _ → isProp→isSet PT.squash₁)
    (λ f → PT.map (λ { (g , p) → ∣ g ∣₂ , cong ∣_∣₂ p })
      (isConnectedSuc→isSurjection
        (isConnectedFun≤ 1 _ _ range (isConnectedSuspMap n m)) f))

module InRange (n m : ℕ) (range : 2 ≤ ((m + suc m) ∸ n)) where

  suspension-connected : isConnectedFun 2 (suspMap {A = S₊∙ (suc m)} n)
  suspension-connected =
    isConnectedFun≤ 2 _ _ range (isConnectedSuspMap n m)

  suspension-iso : Iso (π' (suc n) (S₊∙ (suc m)))
                       (π' (suc (suc n)) (S₊∙ (suc (suc m))))
  suspension-iso = compIso setTruncTrunc2Iso
    (compIso (connectedTruncIso 2
      (suspMap {A = S₊∙ (suc m)} n) suspension-connected)
      (invIso setTruncTrunc2Iso))

  suspension-group-iso : GroupIso (π'Gr n (S₊∙ (suc m)))
    (π'Gr (suc n) (S₊∙ (suc (suc m))))
  fst suspension-group-iso = suspension-iso
  snd suspension-group-iso = makeIsGroupHom
    (elim2 (λ _ _ → isSetPathImplicit)
      (λ f g → IsGroupHom.pres· (snd (suspMapπ'Hom n)) ∣ f ∣₂ ∣ g ∣₂))

  suspension-equivalence : GroupEquiv (π'Gr n (S₊∙ (suc m)))
    (π'Gr (suc n) (S₊∙ (suc (suc m))))
  suspension-equivalence = GroupIso→GroupEquiv suspension-group-iso

  suspension-is-actual-map : (x : π' (suc n) (S₊∙ (suc m)))
    → equivFun (fst suspension-equivalence) x ≡ suspMapπ' n x
  suspension-is-actual-map =
    Cubical.HITs.SetTruncation.elim (λ _ → isSetPathImplicit) (λ _ → refl)

module Complex = InRange 3 2 (0 , refl)
module Quaternionic = InRange 7 4 (0 , refl)
module Octonionic = InRange 15 8 (0 , refl)

module ComplexBoundary = SurjectiveRange 2 1 (0 , refl)
module QuaternionicBoundary = SurjectiveRange 6 3 (0 , refl)
module OctonionicBoundary = SurjectiveRange 14 7 (0 , refl)

private
  subtract-prefix : (a b : ℕ) → (a + b) ∸ a ≡ b
  subtract-prefix zero b = refl
  subtract-prefix (suc a) b = subtract-prefix a b

  range-arithmetic : (r k : ℕ)
    → ((k + suc r) + suc (k + suc r)) ∸ (k + suc (r + r)) ≡ k + 2
  range-arithmetic r k =
    cong (_∸ (k + suc (r + r))) addition
    ∙ subtract-prefix (k + suc (r + r)) (k + 2)
    where
    addition : (k + suc r) + suc (k + suc r)
      ≡ (k + suc (r + r)) + (k + 2)
    addition = solveℕ!

-- Every further suspension after the first Hopf suspension is an actual
-- group equivalence. r is the fibre-sphere dimension (1, 3, or 7).
module Later (r k : ℕ) where
  range : 2 ≤ (((k + suc r) + suc (k + suc r)) ∸ (k + suc (r + r)))
  range = k , sym (range-arithmetic r k)

  module Step = InRange (k + suc (r + r)) (k + suc r) range
  open Step public
