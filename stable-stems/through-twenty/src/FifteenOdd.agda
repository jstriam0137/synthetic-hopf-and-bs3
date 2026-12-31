{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenOdd where

-- The odd summand of the fifteenth stable stem. Double suspension
-- preserves the fifth-primary class from S³ and its exact exponent.
-- The same comparison away from 30 excludes every other odd prime.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ChosenCharts using (C; _⊕_)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse; compose)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (Reduced; module Along)
open import OddGraph15 using (E²)
open import OddLower15 using (lift₅; lift₃; from-five; from-three)
open import FifteenGenerated using (V; generated)
open import FifteenBinary using (L; module Test)
open import FifteenBinaryEstimate using (quotient)
import OddComplement
import SmallPrimeTest
import FifteenThirdExponent as Third
import FifteenCircleFive as Five
import FifteenCubic as Three
import FiveDouble
import StemSeven.CoprimeSplit as CRT

G = Stem.G 15 0
A = π'Gr 17 (S₊∙ 3)
comm = π'-comm 30 {A = S₊∙ 17}
module Primary = Torsion G comm 5
module Source = Torsion A (π'-comm 16 {A = S₊∙ 3}) 5
module Criterion = SmallPrimeTest.Test G using (Away; Period)

abstract
  division : Divides 5 lift₃
  division = By.compose 5 (E² 0) lift₅ FiveDouble.division
    (from-five 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl))

  away : Criterion.Away
  away p h t v x r = T.rec (GroupStr.is-set (snd G) _ _)
    (λ { (z , _ , e) → sym (snd unit G x r) ∙ cong (pos (fst unit) ℤ[ G ]·_)
      (cong (pos 30 ℤ[ G ]·_) (sym e) ∙ sym (homPresℤ· lift₃ z (pos 30))
        ∙ cong (fst lift₃) (Third.exponent z) ∙ IsGroupHom.pres1 (snd lift₃))
      ∙ rUnitℤ· G _ })
    (from-three p h t v _ x (r ∙ sym (IsGroupHom.pres1 (snd lift₃))))
    where
    unit : Inverse p 30
    unit = compose h (compose t v)

private
  module P = Along 5 (π'-comm 16 {A = S₊∙ 3}) comm lift₃ division Five.reduced
    using (equivalence; target)
  module O = OddComplement.For V 6 using (module AtPrimes)
  module F = O.AtPrimes generated (Test.Bounded.halves (quotient 7 Test.q Test.exponent))
    away Three.reduced P.target using (identify; on-image)
  module Split = CRT.On.Split G comm 3 5 (inverse 3 5 2 3 refl) using (equivalence)

reduced : Reduced 5 G
reduced = P.target

equivalence : GroupEquiv Source.group Primary.group
equivalence = P.equivalence

chart : T.∥ GroupEquiv (C 5) Primary.group ∥₁
chart = T.map (λ e → compGroupEquiv e equivalence) Five.chart

Odd = C 3 ⊕ C 5

identify : GroupEquiv (Three.Primary.group ⊕ Primary.group) L
identify = compGroupEquiv Split.equivalence F.identify

odd : T.∥ GroupEquiv Odd L ∥₁
odd = T.map2 (λ e f → compGroupEquiv (GroupEquivDirProd e f) identify) Three.chart chart

exponent : (x : fst L) → Criterion.Period 15 (fst x)
exponent = F.on-image
