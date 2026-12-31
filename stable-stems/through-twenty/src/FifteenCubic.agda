{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenCubic where

-- The full 3-primary subgroup of the fifteenth stable stem is
-- cyclic of order three. Its marked generator is the stabilization
-- of the unique order-three lift on S³ of the prescribed triple
-- of ζ₇ under the cubic James map.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Relation.Nullary using (¬_)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (Reduced; module Along)
open import ChosenCharts using (C)
open import ThreeByThree using (send; Period)
open import ElevenThreePrimary using (Root)
open import ThirdCubicInvariant using (James; Agreement)
import FifteenThird as X
import FifteenFifth as F
import FifteenSeventh as S
import FifteenNinth as N
import OddGraph15 as O

module R = Stem 15 using (G; dimension; stabilize)
G = R.G 0
comm = π'-comm 30 {A = S₊∙ 17}
module Primary = Torsion G comm 3
E⁶ = compGroupHom F.E² (compGroupHom S.E² N.E²)
E¹⁴ = compGroupHom E⁶ O.f
private module D = By 3 using (compose; equivalence)

abstract
  square : Divides 3 E¹⁴
  square = D.compose E⁶ O.f (D.compose F.E² (compGroupHom S.E² N.E²)
    F.square (D.compose S.E² N.E² S.square N.square)) (O.up 3 (inverse 3 2 2 1 refl))

private module P = Along 3 X.comm comm E¹⁴ square X.reduced using (equivalence; reflect; target)

reduced : Reduced 3 G
reduced = P.target

equivalence : GroupEquiv X.Primary.group Primary.group
equivalence = P.equivalence

chart : T.∥ GroupEquiv (C 3) Primary.group ∥₁
chart = T.map (λ e → compGroupEquiv e equivalence) X.chart

module Mark (w : Root) (h : James) (a : Agreement h) where
  module U = X.Mark w h a
  generator = fst E¹⁴ U.α
  marked : GroupEquiv (C 3) Primary.group
  marked = compGroupEquiv U.chart equivalence
  abstract
    one : fst (fst (fst marked) (1 , tt)) ≡ generator
    one = cong (fst E¹⁴) (GroupStr.·IdR (snd X.G) U.α)

    period : Period 3 G generator
    period = send {n = 3} E¹⁴ U.α U.period

    nonzero : ¬ (generator ≡ 1π' 32)
    nonzero t = U.nonzero (P.reflect U.α U.period t)

module Sphere (k : ℕ) where
  H = R.G k
  local = π'-comm (k Cubical.Data.Nat.Base.+ 30) {A = S₊∙ (R.dimension k)}
  module Part = Torsion H local 3 using (group)
  E = GroupEquiv→GroupHom (R.stabilize k)
  private module Q = Along 3 comm local E (D.equivalence (R.stabilize k)) reduced

  reduced-at : Reduced 3 H
  reduced-at = Q.target

  chart-at : T.∥ GroupEquiv (C 3) Part.group ∥₁
  chart-at = T.map (λ e → compGroupEquiv e Q.equivalence) chart

  module At (w : Root) (h : James) (a : Agreement h) where
    module M = Mark w h a using (generator; marked; one)
    generator = fst E M.generator
    marked : GroupEquiv (C 3) Part.group
    marked = compGroupEquiv M.marked Q.equivalence
    one : fst (fst (fst marked) (1 , tt)) ≡ generator
    one = cong (fst E) M.one
