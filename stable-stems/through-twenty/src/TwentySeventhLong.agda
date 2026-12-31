{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeventhLong where

-- An order-eight lift on S⁹ descends uniquely through the binary
-- suspension equivalences to S⁸ and S⁷. The whole order is visible
-- in the stable stem and the fourth multiple is κν².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import OddSphereFiniteness using (module Odd)
open import StemSeven.TorsionTransfer using (module Torsion)
open import KappaNuSquare using (X)
open import TwentyEightNine public using (A₇; A₈; A₉; c₇; c₈; c₉)
open import TwentyEightNine using (pair; module High)
open import TwentyNinthFourth using (Fourth; high; long; order)
import TwentyNinthFourth
import TwentyMiddleSizes
import OrderEightLift
import IndexedSuspensions as I

B₇ = Torsion.group A₇ c₇ 8
B₈ = Torsion.group A₈ c₈ 8
B₉ = Torsion.group A₉ c₉ 8
up = iterate 26 6 39
up₈ = iterate 27 7 38

module From (v : fst A₉) (p : Fourth (fst high v)) where
  private
    module Lifted = OrderEightLift.Along c₉ high TwentyMiddleSizes.nine
      (Odd.bounded 3 19) (fst high v) (order _ p) (long _ p) T.∣ v , refl ∣₁

  nine : GroupEquiv (ℤGroup/ 8) B₉
  nine = Lifted.chart

  eight : GroupEquiv (ℤGroup/ 8) B₈
  eight = compGroupEquiv nine (invGroupEquiv (High.step 3))

  seven : GroupEquiv (ℤGroup/ 8) B₇
  seven = compGroupEquiv nine (invGroupEquiv (pair 3))

  generator = fst (fst (fst seven) fone)
  open Lifted public using (exponent; faithful)
  abstract
    marked-nine : fst high (fst (fst (fst nine) fone)) ≡ fst high v
    marked-nine = Lifted.marked

    marked-eight : fst up₈ (fst (fst (fst eight) fone)) ≡ fst high v
    marked-eight = I.Classes.unpack 65 45 _ _ (split 27 7 1 37 (fst (fst (fst eight) fone)))
      ∙ cong (fst high) (cong fst (secEq (fst (High.step 3)) (fst (fst nine) fone)))
      ∙ marked-nine

    marked-seven : fst up generator ≡ fst high v
    marked-seven = I.Classes.unpack 65 45 _ _ (split 26 6 2 37 generator)
      ∙ cong (fst high) (cong fst (secEq (fst (pair 3)) (fst (fst nine) fone)))
      ∙ marked-nine

    fourth : Fourth (fst up generator)
    fourth = subst Fourth (sym marked-seven) p

    survives : ¬ Period 4 X (fst up generator)
    survives = long _ fourth

abstract
  marked : T.∥ Σ[ x ∈ fst B₇ ] Fourth (fst up (fst x)) ∥₁
  marked = T.map (λ { (v , p) → fst (fst (From.seven v p)) fone ,
    From.fourth v p }) TwentyNinthFourth.exists

  exists : T.∥ Σ[ x ∈ fst A₇ ] Period 8 A₇ x × (¬ Period 4 X (fst up x)) ∥₁
  exists = T.map (λ { (x , e) → fst x , snd x , long _ e }) marked

  chart : T.∥ GroupEquiv (ℤGroup/ 8) B₇ ∥₁
  chart = T.map (λ { (v , p) → From.seven v p }) TwentyNinthFourth.exists
