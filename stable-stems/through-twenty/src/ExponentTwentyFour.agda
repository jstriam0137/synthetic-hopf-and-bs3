{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ExponentTwentyFour where

-- Assemble integral coordinates from a sharp binary exponent, a
-- reduced ternary part, and the exclusion of other primes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)
open import ThreeByThree using (Period)
open import ChosenCharts using (_⊕_)
open import DyadicScale using (doubles)
open import BinarySaturation using (Part)
import StemSeven.CoprimeSplit as CRT
import ReducedOddPeriod

module At {G : Group₀} (c : Comm G) (eight : (x : Part G) → Period 8 G (fst x)) where
  module B = Torsion G c 8
  module D = Torsion G c 3
  private
    module A = GroupStr (snd G)
    module M = CRT.On G c
    module E = M.Split 8 3 (inverse 8 3 3 1 refl)

    abstract
      reduced : Reduced 8 G
      reduced x h = eight (x , T.∣ 6 , doubles G 6 x ∙ multiply G x 8 8 ∙ h ∣₁)

    module O = ReducedOddPeriod.On G 4 reduced
  abstract
    full : T.∥ O.Finite ∥₁ →
      ((r : ℕ) (x : fst G) → Period (suc (2 · r)) G x → Period 3 G x) →
      (x : fst G) → Period 24 G x
    full finite odd x = multiply G x 3 8 ∙ T.rec (A.is-set _ _)
      (λ { (r , t) → odd r _ (t x) }) (O.odd finite)

    halve : ((x : fst G) → Period 48 G x) → (x : fst G) → Period 24 G x
    halve t x = multiply G x 8 3 ∙ eight (pos 3 ℤ[ G ]· x ,
      T.∣ 4 , doubles G 4 _ ∙ sym (multiply G x 16 3) ∙ t x ∣₁)

  chart : {X Y : Group₀} → GroupEquiv X B.group → GroupEquiv Y D.group →
    ((x : fst G) → Period 24 G x) → GroupEquiv (X ⊕ Y) G
  chart b d exp = compGroupEquiv (CRT.product b d) (compGroupEquiv E.equivalence (M.full 24 exp))
