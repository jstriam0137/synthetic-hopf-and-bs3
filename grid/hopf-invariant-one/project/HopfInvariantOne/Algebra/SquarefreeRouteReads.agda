{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeRouteReads where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.Empty as E
import Cubical.Data.FinData as F
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Block
import HopfInvariantOne.Algebra.SquarefreeBlockRoutes as Routes

module At (n : ℕ) (a b : Mask n) where
  module B = Block.At n using (Slot; order; match; module Pair)
  m = B.order b .fst
  e : F.Fin m ≃ B.Slot b
  e = compEquiv FinData≃SumFin (invEquiv (B.order b .snd))
  module R = Routes.With m using (Route; route; assign; section′)
  module X = B.Pair a b using (Assignment; Reads)
  route-of : X.Assignment → R.Route a
  route-of f = R.route a (λ x → invEq e (f x))
  convert : ∀ f x → R.assign a (route-of f) x ≡ invEq e (f x)
  convert f = R.section′ a (λ x → invEq e (f x))
  module From (value : R.Route a → F.Fin m → F.Fin n → Bool)
    (vacant : ∀ r i h → ((x : B.Slot a) → R.assign a r x ≡ i → E.⊥) → value r i h ≡ false)
    (singleton : ∀ r x h → ((y : B.Slot a) → R.assign a r y ≡ R.assign a r x → y ≡ x) →
      value r (R.assign a r x) h ≡ B.match (x .fst) h) where
    cell : X.Assignment → B.Slot b → Bool
    cell f y = value (route-of f) (invEq e y) (y .fst)
    private
      reflect : ∀ u v → invEq e u ≡ invEq e v → u ≡ v
      reflect u v p = sym (secEq e u) ∙ cong (e .fst) p ∙ secEq e v
    reads : X.Reads
    X.Reads.block reads = cell
    X.Reads.vacant reads f y empty = vacant (route-of f) (invEq e y) (y .fst) λ x assigned →
      empty x (reflect (f x) y (sym (convert f x) ∙ assigned))
    X.Reads.singleton reads f x only = cong (λ i → value (route-of f) i (f x .fst)) (sym (convert f x))
      ∙ singleton (route-of f) x (f x .fst) λ z p → only z
        (reflect (f z) (f x) (sym (convert f z) ∙ p ∙ convert f x))
