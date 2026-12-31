{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSixExact where

-- The integral EHP comparison on the sixth sphere uses two zero
-- columns after the fourth James cell. It gives exactness in the
-- middle and identifies both sides of the preceding boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SixHopfParity using (module L)
import SixRestriction as R
import SixJames
import SixFibre
import SixFourthFibre
open IsGroupHom

A₅ = π'Gr 19 (S₊∙ 5)
A₆ = π'Gr 20 (S₊∙ 6)
Y = π'Gr 20 (S₊∙ 11)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 19
H : SixJames.James → GroupHom A₆ Y
H h = L.H h 19

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  open SixFourthFibre.On h p public using (module D; module F; module G; module Range; lift)

  abstract
    acyclic : All G.fib 20
    acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 20
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
        U 21 (Range.C.embedding U 22 ((Range.through U ,
          Range.off U 16 (Range.N.away U 2 0 8 refl) (Range.N.away U 1 5 3 refl)
            (Range.Dom.away U 4 0 3 refl)) ,
          Range.off U 17 (Range.N.away U 2 1 7 refl) (Range.N.away U 1 6 2 refl)
            (Range.Dom.away U 4 1 2 refl))))) (pt F.fib)

  private
    c = isConnectedSubtr 3 6 D.second
    abstract
      high : isContr (π' 20 G.fib)
      high = detect 19 G.fib c acyclic
      mid : isContr (π' 19 G.fib)
      mid = detect 18 G.fib c (λ U → down U 19 (acyclic U))
      low : isContr (π' 18 G.fib)
      low = detect 17 G.fib c (λ U → down U 18 (down U 19 (acyclic U)))

  private module Comparison = SixFibre.Along D.j

  upper : isEquiv (fst (G.A→B 19))
  upper = Comparison.inclusion 18 mid high

  lower-test : isEquiv (fst (G.A→B 18))
  lower-test = Comparison.inclusion 17 low mid

  module Next = L.Degree h D.j (λ _ → refl) 19 upper
  module Last = L.Degree h D.j (λ _ → refl) 18 lower-test
  open Next public using (exact)
  open Last public using (boundary; hit; following; previous)
  open L.With h D.j (λ _ → refl) 19 public using (annihilate)
