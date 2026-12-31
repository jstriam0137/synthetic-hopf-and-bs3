{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenThirdIntegral where

-- The two given charts recover the integral group. The adjacent
-- diagonals on S² and S⁴ use the complex and quaternionic Hopf maps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.CoprimeSplit as CRT
open import ChosenCharts using (C; _⊕_)
open import ThirteenLow using (module Hopf)
open import UnstableClient using (quaternionic)
open import ThreeByThree using (Period)
open import KleinByKlein using (Model)
open import TenthCircleBounds using (module TwentyOne)
open import FifteenThroughSeven using (G₇)
open import EighteenThirdKernel using (G; c)
open import EighteenThirdLift using (module Bit)
import EighteenThirdAway as Away
import EighteenThirdExponent as Binary
import EighteenThirdTernary as Ternary
import NineteenFive
import OddTorsionTest
import ReducedOddPeriod
open IsGroupHom

P = Model ⊕ C 3
Q = G₇ ⊕ P

private
  module A = GroupStr (snd G)
  module M = CRT.On G c using (module Split; full)
  module E = M.Split 4 3 (inverse 4 3 3 2 refl) using (equivalence)
  module O = ReducedOddPeriod.On G 2 (λ x t → Binary.reduced 4 x (multiply G x 4 4 ∙ t)) using (odd)

  abstract
    odd : (r : ℕ) (x : fst G) → Period (suc (2 · r)) G x → Period 3 G x
    odd = OddTorsionTest.At.three G Away.At.free Ternary.reduced NineteenFive.Eighteen.three

abstract
  exponent : (x : fst G) → Period 12 G x
  exponent x = multiply G x 3 4 ∙ T.rec (S.squash₂ _ _)
    (λ { (r , p) → odd r _ (p x) }) (O.odd TwentyOne.exponent)

module With (b : GroupEquiv Model Bit.group) where
  twenty-one-three : GroupEquiv P G
  twenty-one-three = compGroupEquiv (CRT.product b Ternary.chart)
    (compGroupEquiv E.equivalence (M.full 12 exponent))

  twenty-one-two : GroupEquiv P (π'Gr 20 (S₊∙ 2))
  twenty-one-two = compGroupEquiv twenty-one-three (Hopf.chart 18)

  twenty-two-four : GroupEquiv G₇ (π'Gr 21 (S₊∙ 7)) → GroupEquiv Q (π'Gr 21 (S₊∙ 4))
  twenty-two-four a = compGroupEquiv (GroupEquivDirProd a twenty-one-three) (quaternionic 20)

  abstract
    binary : (i : fst Model) → fst (fst twenty-one-three) (i , fzero) ≡ fst (fst (fst b) i)
    binary i = cong (fst (fst (fst b) i) A.·_) (cong fst (pres1 (snd Ternary.chart))) ∙ A.·IdR _

    ternary : fst (fst twenty-one-three) ((fzero , fzero , fzero) , fone) ≡ Ternary.generator
    ternary = cong (A._· Ternary.generator) (cong fst (pres1 (snd b))) ∙ A.·IdL _
