{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenNinth where

-- Double suspension π₂₂(S⁷) → π₂₄(S⁹) carries the marked
-- order-three subgroup isomorphically to the full 3-primary subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (Reduced; module Along)
open import ChosenCharts using (C; K)
open import ElevenThreePrimary using (Root)
open import ThirdCubicInvariant using (James; Agreement)
open import ThreeByThree using (send; Period)
open import PrimaryHeight using (cancel)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (along; both; period)
open import BS3OctonionicProjection using (projection)
open import MarkedSeventh using (seventh-stem)
open import EighthClassification using (eighth-stem)
open import FourteenthSixDescent using (A₇; E₆)
open import FourteenthDescent using (A₉)
open import FourteenFifthBounds using (nine)
open import EightLetterKernel using (P)
import SevenThirdWitness as W
import SevenThirdChart
import EightLetterComparison as J
import EightLetterKernel
import FourteenOctonionKernel as O
import OctonionicSplitting as Oct
import PrimarySummand
import EighthSuspension as V
import FifteenSeventh as X
open IsGroupHom

G = π'Gr 23 (S₊∙ 9)
comm = π'-comm 22 {A = S₊∙ 9}
module Primary = Torsion G comm 3
first = suspMapπ'Hom {A = S₊∙ 7} 21
E² = compGroupHom first V.next

private
  module A = SevenThirdChart.At nine using (module From; killed; period)
  module B = GroupStr (snd (π'Gr 22 (S₊∙ 8)))
  module R = By 3 using (compose)
  e = seventh-stem 6
  y = fst (fst e) (80 , tt)
  v = fst P y

  abstract
    klein : Killed 2 K
    klein = both {C 2} {C 2} 2 (period 1 1) (period 1 1)

    tail : (x : fst X.G) → fst (fst (Oct.splitting 21)) (1π' 23 , x) ≡ fst first x
    tail x = Oct.formula 21 _ x ∙ cong (B._· fst first x)
      (pres1 (snd (π'∘∙Hom 22 projection))) ∙ B.·IdL _

    ternary : Period 3 V.A v
    ternary = send {n = 3} P y (send {n = 3} (GroupEquiv→GroupHom e) (80 , tt) refl)

    nonzero : ¬ isInKer P y
    nonzero q = snotz (cong fst (sym (retEq (fst e) (80 , tt))
      ∙ cong (invEq (fst e)) (cancel {V.U} 3 2 (inverse 3 2 2 1 refl) y
        (send {n = 3} (GroupEquiv→GroupHom e) (80 , tt) refl)
        (O.reflects y (cong (fst O.project) q ∙ pres1 (snd O.project))) ∙ sym (pres1 (snd e)))
      ∙ retEq (fst e) (0 , tt)))

    dies : isInKer V.E v
    dies = cancel {A₉} 3 64 (inverse 3 64 1 21 refl) _ (send {n = 3} V.E v ternary) (nine _)

  module At (x : fst A₇) (t : ¬ isInIm E₆ (pos 64 ℤ[ A₇ ]· x))
      (h : J.James) (p : J.Agreement h) where
    module N = A.From x t using (a; nz)
    z = fst O.E₇ N.a

    abstract
      outside : ¬ isInIm P z
      outside = T.rec Empty.isProp⊥ (λ { (w , q) → N.nz (O.injective _ (sym q
        ∙ O.only w (cong (fst O.project) q ∙ O.forget _))) })

    module D = V.On h p P z outside
      (EightLetterKernel.On.preimage h p z (A.killed N.a (A.period x)))

    abstract
      next : Divides 3 V.next
      next = D.square (along 2 (eighth-stem 7) klein)
        (D.reflect (seventh-stem 8) y ternary nonzero dies)

import EightLetterFibre

abstract
  correction : (h : J.James) (p : J.Agreement h) →
    T.∥ GroupEquiv (C 3) (π'Gr 21 (EightLetterFibre.On.G.fib h p)) ∥₁
  correction h p = T.rec T.squash₁ (λ { (x , t) → At.D.chart x t h p }) W.witness

  entrance : Divides 3 first
  entrance = PrimarySummand.At.along 3 {π'Gr 22 (S₊∙ 15)} {X.G} 2
    (inverse 3 2 2 1 refl) (along 2 (eighth-stem 5) klein) (Oct.splitting 21) first tail

  next : Divides 3 V.next
  next b c r = T.rec T.squash₁ (λ { (x , t) → T.rec T.squash₁
    (λ { (h , p) → At.next x t h p b c r }) J.extension }) W.witness

  square : Divides 3 E²
  square = R.compose first V.next entrance next

private module P = Along 3 X.comm comm E² square X.reduced using (equivalence; target)

reduced : Reduced 3 G
reduced = P.target

equivalence : GroupEquiv X.Primary.group Primary.group
equivalence = P.equivalence

chart : T.∥ GroupEquiv (C 3) Primary.group ∥₁
chart = T.map (λ e → compGroupEquiv e equivalence) X.chart

module Mark (w : Root) (h : James) (a : Agreement h) where
  module U₀ = X.Mark w h a using (generator; marked; one)
  generator = fst E² U₀.generator
  marked : GroupEquiv (C 3) Primary.group
  marked = compGroupEquiv U₀.marked equivalence
  abstract
    one : fst (fst (fst marked) (1 , tt)) ≡ generator
    one = cong (fst E²) U₀.one
