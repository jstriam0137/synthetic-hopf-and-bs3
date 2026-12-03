{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.FiniteCyclePreimages where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.FinSet.Base using (isFinSet; FinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (Ker; isInKer; isInIm)
import Cubical.Data.FinSet.FiniteChoice as Choice
import Cubical.HITs.PropositionalTruncation as PT

module At {A B C : AbGroup ℓ-zero} (incoming : AbGroupHom A B) (outgoing : AbGroupHom B C)
  (finiteB : isFinSet (B .fst)) (finiteC : isFinSet (C .fst)) where
  cycles : FinSet ℓ-zero
  cycles = Ker outgoing , isFinSetFiber (_ , finiteB) (_ , finiteC) (outgoing .fst) _
  Splitting = (z : Ker outgoing) → fiber (incoming .fst) (z .fst)
  choose : ((z : B .fst) → isInKer outgoing z → isInIm incoming z) → PT.∥ Splitting ∥₁
  choose exact = Choice.choice cycles (λ z → fiber (incoming .fst) (z .fst)) (λ z → exact (z .fst) (z .snd))
