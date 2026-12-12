{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddOctonionClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Client using (K; AtOne; G)
open import StemSeven.FromThree using (S)
open import StemSeven.SixKernel using (E)
open import BS3Seventh using (projection; spherical; σ)
open import OctonionicSquares using (MooreSquare; ProjectiveSquare; generator-criterion)
import OddDesuspension

module Low = OddDesuspension.On projection spherical
open Low public using (β; period; four-suspensions; whitehead; unique-lift;
  moore-coordinate; projective-coordinate; module Generated)

six-suspensions : fst E β ≡ pos 16 ℤ[ G ]· Low.Q.P.x
six-suspensions = Low.six-suspensions

low-test : AtOne K σ ≃
  ((¬ pos 5 ℤ[ S ]· β ≡ GroupStr.1g (snd S)) × (¬ pos 3 ℤ[ S ]· β ≡ GroupStr.1g (snd S)))
low-test = Low.criterion

square-test : AtOne K σ ≃ (T.∥ MooreSquare ∥₁ × T.∥ ProjectiveSquare ∥₁)
square-test = generator-criterion
