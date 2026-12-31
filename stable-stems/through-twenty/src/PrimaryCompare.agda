{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryCompare where

-- Compare the p-primary parts of two groups through a common source,
-- with no finiteness hypothesis on the source.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Reflects)
open import PrimaryHeight using (cancel)
open import MultipleLift using (Divides)
open import PrimeTransfer using (Reduced; module Along)

abstract
  reduce : {A : Group₀} (p m : ℕ) → Inverse p m → Killed (m · p) A → Reduced p A
  reduce {A} p m v bound x k = cancel {A} p m v _ k (sym (multiply A x m p) ∙ bound x)

module Through (p : ℕ) {A X Y : Group₀} (a : Comm A) (c : Comm X) (d : Comm Y)
    (q : GroupHom A X) (j : GroupHom A Y)
    (u : Divides p q) (v : Divides p j)
    (test : Reflects p q) (small : Reduced p X) where
  private
    abstract
      source : Reduced p A
      source x t = test _ t (homPresℤ· q x (pos p)
        ∙ small _ (cong (pos p ℤ[ X ]·_) (sym (homPresℤ· q x (pos p)))
          ∙ send {n = p} q _ t))
    module F = Along p a c q u source
    module G = Along p a d j v source

  reduced : Reduced p Y
  reduced = G.target

  chart : GroupEquiv (Torsion.group X c p) (Torsion.group Y d p)
  chart = compGroupEquiv (invGroupEquiv F.equivalence) G.equivalence
