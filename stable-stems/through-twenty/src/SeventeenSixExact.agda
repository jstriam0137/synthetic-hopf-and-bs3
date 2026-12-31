{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenSixExact where

-- The fourth vanishing column above the 20-cell makes E₅
-- exact on π₂₃(S⁶). The incoming boundary has exponent six.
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
open import FibreCohomology using (fibre)
open import SixFibreDetection using (All; detect)
open import SixHopfParity using (module L)
import SixRestriction as R
import SixJames
import SixFibre
import SixFourthFibre
import SixteenSixExact
open import ChosenCharts using (C; _⊕_)
open import ThirteenUpperCharts using (twenty-four-eleven)
open import PeriodCharts using (period; along; both)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open IsGroupHom

A₅ = π'Gr 21 (S₊∙ 5)
A₆ = π'Gr 22 (S₊∙ 6)
Y = π'Gr 22 (S₊∙ 11)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 21
H : SixJames.James → GroupHom A₆ Y
H h = L.H h 21

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  open SixFourthFibre.On h p public using (module D; module F; module G; module Range; lift)

  abstract
    acyclic : All G.fib 22
    acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 22
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
        U 23 (Range.C.embedding U 24 ((((Range.through U ,
          Range.off U 16 (Range.N.away U 2 0 8 refl) (Range.N.away U 1 5 3 refl)
            (Range.Dom.away U 4 0 3 refl)) ,
          Range.off U 17 (Range.N.away U 2 1 7 refl) (Range.N.away U 1 6 2 refl)
            (Range.Dom.away U 4 1 2 refl)) ,
          Range.off U 18 (Range.N.away U 2 2 6 refl) (Range.N.away U 1 7 1 refl)
            (Range.Dom.away U 4 2 1 refl)) ,
          Range.off U 19 (Range.N.away U 2 3 5 refl) (Range.N.away U 1 8 0 refl)
            (Range.Dom.away U 4 3 0 refl))))) (pt F.fib)

  private
    c = isConnectedSubtr 3 6 D.second
    abstract
      high : isContr (π' 22 G.fib)
      high = detect 21 G.fib c acyclic
      mid : isContr (π' 21 G.fib)
      mid = detect 20 G.fib c (SixteenSixExact.On.acyclic h p)

  private module Comparison = SixFibre.Along D.j

  upper : isEquiv (fst (G.A→B 21))
  upper = Comparison.inclusion 20 mid high

  module Next = L.Degree h D.j (λ _ → refl) 21 upper
  open Next public using (exact; boundary; hit; following; previous)
  open L.With h D.j (λ _ → refl) 21 public using (annihilate)

  private
    Z = π'Gr 23 (S₊∙ 11)
    abstract
      six : Killed 6 Z
      six = along 6 twenty-four-eleven
        (both {C 2 ⊕ C 3} {C 2} 6 (both {C 2} {C 3} 6 (period 1 3) (period 2 2)) (period 1 3))
  abstract
    kernel : (x : fst A₅) → isInKer E₅ x → Period 6 A₅ x
    kernel x q = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 6 ℤ[ A₅ ]·_) (sym t)
      ∙ send {n = 6} boundary v (six v) }) (previous x q)
