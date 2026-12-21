{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthLifts where

-- Five simultaneous desuspensions of the factors of a product in
-- degree twelve. The only unstable inputs are in stems 8 through 11.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupEquiv; compSurjective)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
import CriticalSuspension as Eight
import NineSplitting as Nine
import TenthSuspensions as Ten
import ElevenStability as Eleven

private
  onto : {F G : Group₀} (e : GroupEquiv F G) → isSurjective (GroupEquiv→GroupHom e)
  onto e x = T.∣ invEq (fst e) x , secEq (fst e) x ∣₁

  module Range (s d : ℕ) where
    open Stem s
    two : (i : ℕ) → GroupEquiv (G i) (G (2 + i))
    two i = compGroupEquiv (step i) (step (suc i))
    five : GroupEquiv (G d) (G (5 + d))
    five = compGroupEquiv (compGroupEquiv (two d) (two (2 + d))) (step (4 + d))

  abstract
    stable-nine : isSurjective (iterate 17 8 2)
    stable-nine x = T.∣ fst (iterate 14 5 3) (fst (fst Nine.six) (invEq (fst Nine.stable) x)) ,
      secEq (fst Nine.stable) x ∣₁

    stable-eleven : isSurjective (iterate 19 8 4)
    stable-eleven x = T.map (λ { (v , q) → fst (iterate 15 4 4) v , q }) (Eleven.onto x)

abstract
  stable : (s d : ℕ) → isSurjective (iterate (Stem.index s d) (suc (d + s)) 5)
  stable s d = onto (Range.five s d)

  eight : isSurjective (iterate 16 8 5)
  eight = compSurjective Eight.Square.E (GroupEquiv→GroupHom (Stem.stabilize 8 4))
    Eight.Square.suspension-onto (onto (Stem.stabilize 8 4))

  nine : isSurjective (iterate 17 8 5)
  nine = compSurjective (iterate 17 8 2) (GroupEquiv→GroupHom (Stem.stabilize 9 3))
    stable-nine (onto (Stem.stabilize 9 3))

  ten : isSurjective (iterate 18 8 5)
  ten = compSurjective Ten.from-nine (GroupEquiv→GroupHom (Stem.stabilize 10 2))
    Ten.stable-nine (onto (Stem.stabilize 10 2))

  ten-inner : isSurjective (iterate 19 9 5)
  ten-inner = compSurjective Ten.from-ten (GroupEquiv→GroupHom (Stem.stabilize 10 3))
    Ten.stable-ten (onto (Stem.stabilize 10 3))

  eleven : isSurjective (iterate 19 8 5)
  eleven = compSurjective (iterate 19 8 4) (GroupEquiv→GroupHom (Stem.stabilize 11 1))
    stable-eleven (onto (Stem.stabilize 11 1))
