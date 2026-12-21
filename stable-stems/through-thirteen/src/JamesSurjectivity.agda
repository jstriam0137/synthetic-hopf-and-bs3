{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesSurjectivity where

-- The James invariant on π₁₈(S⁵) has just two values.
-- Subtracting the stably trivial lift of ν³ gives a suspension,
-- hence stabilization is already surjective from π₁₇(S⁴).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Foundations.Isomorphism using (Iso)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import FiveFibre using (James; Agreement)
open import SevenFibreHopf using (module Adj)
open import JamesEighteen using (source; E; H)
open import JamesCube using (Y; q; twice; live)
open import ThirteenFive using (stabilize; surjective)
open import ThirteenJames using (Stable)
import HopfCoordinates
import MuClassification as M
import FiveJames
import CyclicKernel
import JamesLineTransfer
import JamesEightBoundaries

private
  abstract
    small : Bound 16 (fst Y)
    small l g = T.rec T.squash₁ (λ (e : GroupEquiv HopfCoordinates.V Y) → group-equiv-bound e
      (CyclicKernel.product (fin-bound 2) (CyclicKernel.product (fin-bound 2)
        (CyclicKernel.product (fin-bound 2) (fin-bound 2)))) l g) HopfCoordinates.eighteen-nine

four = compGroupHom E stabilize

module At (h : James) (p : Agreement h) where
  module D = JamesEightBoundaries.At h p
  module A = Adj (S₊∙ 4) 16
  module C = JamesCube.At h p
  module J = JamesEighteen.On h p

  abstract
    killed : (x : fst source) → isInKer D.d (fst (H h) x)
    killed x = D.F.Im-A→B⊂Ker-B→fib 15 (fst D.B₉.down (fst (H h) x))
      T.∣ fst A.down x , sym (Iso.ret (fst D.B₉.adj) (fst (D.F.A→B 16) (fst A.down x))) ∣₁

  module With (c : M.Candidate) where
    module P = D.For c
    module Table = JamesLineTransfer.At {n = 8} {A = source} {B = Y} {C = Stable}
        {D = π'Gr 16 (S₊∙ 4)} {K = D.K} E (H h) D.d stabilize J.desuspend killed
        small P.label (λ {i} {j} → P.distinct {i} {j}) P.covered q twice live C.realize

    abstract
      surj : isSurjective four
      surj = Table.onto surjective

  abstract
    onto-h : isSurjective four
    onto-h = T.rec {P = isSurjective four} (isPropΠ (λ _ → T.squash₁)) With.surj M.exists

abstract
  onto : isSurjective four
  onto = T.rec {P = isSurjective four} (isPropΠ (λ _ → T.squash₁))
    (λ hp → At.onto-h (fst hp) (snd hp)) FiveJames.extension
