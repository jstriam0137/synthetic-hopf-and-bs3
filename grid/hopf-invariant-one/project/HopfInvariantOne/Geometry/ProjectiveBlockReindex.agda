{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockReindex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; false; _and_; false≢true)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeRouteReindex as Reindex
import HopfInvariantOne.Algebra.SquarefreeBlockRoutes as Routes
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Block
open import HopfInvariantOne.Geometry.ProjectiveBlockProducts using (allFinite)

private
  head : ∀ x y → x and y ≡ true → x ≡ true
  head false y p = p
  head true y p = refl
  tail : ∀ x y → x and y ≡ true → y ≡ true
  tail false y p = E.rec (false≢true p)
  tail true y p = p
  take : ∀ b (h : F.Fin b → Bool) → allFinite b h ≡ true → ∀ j → h j ≡ true
  take (suc b) h p F.zero = head (h F.zero) _ p
  take (suc b) h p (F.suc i) = take b (λ j → h (F.suc j)) (tail (h F.zero) _ p) i
  give : ∀ b (h : F.Fin b → Bool) → (∀ j → h j ≡ true) → allFinite b h ≡ true
  give zero h all = refl
  give (suc b) h all = cong₂ _and_ (all F.zero) (give b (λ j → h (F.suc j)) (λ j → all (F.suc j)))
  iff : ∀ x y → (x ≡ true → y ≡ true) → (y ≡ true → x ≡ true) → x ≡ y
  iff false false f g = refl
  iff false true f g = g refl
  iff true false f g = sym (f refl)
  iff true true f g = refl

module Pair {l : ℕ} (a b : Mask l) where
  module B = Block.At l using (Slot; order; module Pair)
  module P = B.Pair a b using (Assignment; module Terms; module Slots)
  open Reindex.Pair a b public using (size; index; assignment; reindex)
  module R = Routes.With size using (Route; assign; route; retract; fold)
  route-of : P.Assignment → R.Route a
  route-of f = R.route a (λ x → invEq index (f x))
  private
    restores : (r : R.Route a) → route-of (assignment r) ≡ r
    restores r = cong (R.route a) (funExt λ x → retEq index (R.assign a r x)) ∙ R.retract a r
    ands : (h : F.Fin size → Bool) → allFinite size h ≡ P.Slots.all (λ y → h (invEq index y))
    ands h = iff _ _ (λ p → P.Slots.all-true _ (λ y → take size h p (invEq index y)))
      (λ p → give size h (λ i → sym (cong h (retEq index i)) ∙ P.Slots.take _ p (index .fst i)))
  formula : (block : R.Route a → F.Fin size → Bool) →
    R.fold a Scalars (λ r → allFinite size (block r)) ≡
    P.Terms.parity (λ f → P.Slots.all (λ y → block (route-of f) (invEq index y)))
  formula block = cong (R.fold a Scalars) (funExt λ r → ands (block r)
    ∙ cong (λ q → P.Slots.all (λ y → block q (invEq index y))) (sym (restores r)))
    ∙ reindex (λ f → P.Slots.all (λ y → block (route-of f) (invEq index y)))
