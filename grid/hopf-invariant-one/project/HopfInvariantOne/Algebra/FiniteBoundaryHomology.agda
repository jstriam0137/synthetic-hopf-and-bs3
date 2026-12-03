{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.FiniteBoundaryHomology where

open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.FinSet.Quotients using (isFinSetQuot)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.FiniteExactImage as I

module At (c : H.ShortComplex ℓ-zero) where
  open H.ShortComplex c
  module C = H.Construction c

  finite : isFinSet (Incoming .fst) → isFinSet (Middle .fst) → isFinSet (Outgoing .fst) → isFinSet (C.Homology .fst)
  finite a b d = isFinSetQuot (_ , z) C.Relation C.Quotient.relation-equivalence
    (λ x y → I.image-decidable {A = Incoming} {B = C.Cycles} C.boundaryHom a z (x C.Zg.- y))
    where z = isFinSetFiber (_ , b) (_ , d) (outgoing .fst) _
