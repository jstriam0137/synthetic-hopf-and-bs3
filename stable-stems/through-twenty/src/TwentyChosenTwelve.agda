{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyChosenTwelve where

-- The section of H₁₂ and both intrinsic summands are specified
-- before any stable chart is chosen.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import ChosenCharts using (C; K; P; _⊕_)
open import KappaNuSquare using (X)
open import TwentyRimBound using (A; c)
open import TwentyElevenTransfer using (E₁₁; injective)
open import TwentyStableReturn using (st₁₁; st₁₂; suspends)
open import TwentyTwelveLift using (H; B; module Hopf)
open import TwentyTwelveLift public using (order; section; read; zero)
import ChosenNinthCube as N
import TwentyChosenEleven
import SplitAxis
open IsGroupHom

private module Intr = TwentyChosenEleven.Intrinsic
module Over {D : Group₀} (e : GroupEquiv D X) (a : GroupEquiv (K ⊕ D) (A 11))
  (mark : (k : fst K) (y : fst D) → fst st₁₁ (fst (fst a) (k , y)) ≡ fst (fst e) y) where
  private
    module U = GroupStr (snd X)
  open SplitAxis.At (c 12) E₁₁ H section injective Hopf.annihilate Hopf.Exact.exact
    read a (N.at 12) public using (chart; kernel; projects)

  abstract
    stable : (k : fst K) (y : fst D) (z : fst P) →
      fst st₁₂ (fst (fst chart) ((k , y) , z)) ≡ fst (fst e) y
    stable k y z = pres· (snd st₁₂) (fst E₁₁ x) (fst section u)
      ∙ cong₂ U._·_ (suspends x ∙ mark k y) (zero u) ∙ U.·IdR _
      where
      x : fst (A 11)
      x = fst (fst a) (k , y)
      u : fst B
      u = fst (fst (N.at 12)) z

module Intrinsic = Over idGroupEquiv Intr.chart Intr.stable

module With (e : GroupEquiv (C 24) X) where
  private module S = TwentyChosenEleven.With e
  open Over e S.chart S.stable public using (chart; kernel; projects; stable)
