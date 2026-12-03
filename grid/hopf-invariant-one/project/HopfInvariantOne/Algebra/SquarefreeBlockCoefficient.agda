{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeBlockCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; false≢true)
open import Cubical.Data.Bool.Base using () renaming (_≟_ to discreteBool)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ; isFinOrdΠ)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.SquarefreeRectangles using (lookup; mask-ext)
import HopfInvariantOne.Algebra.MaximalTensorAssignment as Occupied
import HopfInvariantOne.Algebra.FiniteBlockParity as Fold

private
  false-if : (v : Bool) → (v ≡ true → E.⊥) → v ≡ false
  false-if false ne = refl
  false-if true ne = E.rec (ne refl)
  truth-ext : (x y : Bool) → (x ≡ true → y ≡ true) → (y ≡ true → x ≡ true) → x ≡ y
  truth-ext false false to from = refl
  truth-ext false true to from = from refl
  truth-ext true false to from = sym (to refl)
  truth-ext true true to from = refl

module At (n : ℕ) where
  Slot : Mask n → Type₀
  Slot a = Σ[ i ∈ F.Fin n ] lookup n a i ≡ true
  order : (a : Mask n) → isFinOrd (Slot a)
  order a = isFinOrdΣ (F.Fin n) (n , FinData≃SumFin) _ λ i →
    DecProp→isFinOrd (((lookup n a i ≡ true) , isSetBool _ _) , discreteBool (lookup n a i) true)
  slots : Mask n → FinSet ℓ-zero
  slots a = Slot a , isFinOrd→isFinSet (order a)
  length : Mask n → ℕ
  length a = card (slots a)
  match : (i j : F.Fin n) → Bool
  match i j with F.discreteFin i j
  ... | yes p = true
  ... | no p = false
  self : ∀ i → match i i ≡ true
  self i with F.discreteFin i i
  ... | yes p = refl
  ... | no ne = E.rec (ne refl)
  reflects : ∀ i j → match i j ≡ true → i ≡ j
  reflects i j with F.discreteFin i j
  ... | yes p = λ _ → p
  ... | no ne = λ q → E.rec (false≢true q)
  module Pair (a b : Mask n) where
    Assignment = Slot a → Slot b
    enumeration : isFinOrd Assignment
    enumeration = isFinOrdΠ (Slot a) (order a) (λ _ → Slot b) (λ _ → order b)
    module Slots = Fold.At (order b) using (all; take; all-true)
    module Terms = Fold.At enumeration using (parity; zeroes; single)
    -- A block may read an arbitrary product when its fiber has two or
    -- more factors. Only its values on zero and one factors are fixed.
    record Reads : Type₀ where
      field
        block : Assignment → Slot b → Bool
        vacant : ∀ f y → ((x : Slot a) → f x ≡ y → E.⊥) → block f y ≡ false
        singleton : ∀ f x → ((z : Slot a) → f z ≡ f x → z ≡ x)
          → block f (f x) ≡ match (x .fst) (f x .fst)
    module From (r : Reads) where
      open Reads r
      term : Assignment → Bool
      term f = Slots.all (block f)
      coefficient = Terms.parity term
      module Maximal (bound : length a ≤ length b) (f : Assignment) (nonzero : term f ≡ true) where
        private module O = Occupied.At (slots a) (slots b) bound f using (bijective; only)
        live : ∀ y → block f y ≡ true
        live = Slots.take (block f) nonzero
        bijection : isEquiv f
        bijection = O.bijective (block f) (vacant f) live
        preserves : (x : Slot a) → x .fst ≡ f x .fst
        preserves x = reflects _ _ (sym (singleton f x (O.only bijection x)) ∙ live (f x))
        equal-masks : a ≡ b
        equal-masks = mask-ext n a b λ i → truth-ext (lookup n a i) (lookup n b i) (forward i) (backward i)
          where
          forward : ∀ i → lookup n a i ≡ true → lookup n b i ≡ true
          forward i p = subst (λ j → lookup n b j ≡ true) (sym (preserves (i , p))) (f (i , p) .snd)
          backward : ∀ i → lookup n b i ≡ true → lookup n a i ≡ true
          backward i p = subst (λ j → lookup n a j ≡ true)
            (preserves x ∙ cong fst (secEq (f , bijection) (i , p))) (x .snd)
            where x = invEq (f , bijection) (i , p)
      off : length a ≤ length b → (a ≡ b → E.⊥) → coefficient ≡ false
      off bound ne = Terms.zeroes term λ f → false-if (term f) (λ p → ne (Maximal.equal-masks bound f p))
  module Diagonal (a : Mask n) (r : Pair.Reads a a) where
    private
      module P = Pair a a using (module Terms; module Slots)
      module C = Pair.From a a r using (term; coefficient; module Maximal)
      open Pair.Reads r
      identity : Slot a → Slot a
      identity x = x
      selected : C.term identity ≡ true
      selected = P.Slots.all-true (block identity) λ x → singleton identity x (λ z p → p) ∙ self (x .fst)
    on : C.coefficient ≡ true
    on = P.Terms.single identity C.term
      (λ f ne → false-if (C.term f) λ p → ne (funExt λ x → Σ≡Prop (λ i → isSetBool _ _) (sym (C.Maximal.preserves ≤-refl f p x)))) ∙ selected
