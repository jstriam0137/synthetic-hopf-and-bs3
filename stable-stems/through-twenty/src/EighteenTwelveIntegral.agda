{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveIntegral where

-- The joint suspension and Hopf comparison bounds the kernel of H₁₂
-- by exponent sixteen. Thus H₁₂ identifies the odd factor with the
-- C₁₅ in the seventh stem, including its distinguished generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer as P using (inverse; module Torsion)
open import ChosenCharts using (C; _⊕_)
open import MarkedSeventh using (seventh-stem)
open import ThreeByThree using (Period)
open import PeriodCharts using (both; period; along)
open import StemThree.TwoPrimaryReadout using (multiply)
open import EighteenTwelveDouble using (H₁₂; E₁₂; A₁₂; A₁₃; module J)
import EighteenTwelveDouble as Twelve
open import EighteenBinaryBounds using (c)
open import EighteenTwelveJoint using (joint)
open import EighteenRimIntegral using (eight)
open import EighteenTenBound using (onto)
import EighteenTwelveBinary as Binary
import StemSeven.CoprimeSplit as CRT
import CyclicSubgroupChart

Model = Binary.Model ⊕ C 15
module Odd = Torsion A₁₂ (c 12) 15 using (group)
private
  module A = CRT.On A₁₂ (c 12)
  module Split = A.Split 32 15 (inverse 32 15 15 7 refl) using (equivalence)
  d = π'-comm 26 {A = S₊∙ 21}
  module Axis = CyclicSubgroupChart.At {J.Z} d 13 15 239 refl (seventh-stem 12) using (chart; marked)

abstract
  kernel : (x : fst A₁₂) → isInKer H₁₂ x → Period 16 A₁₂ x
  kernel x t = multiply A₁₂ x 2 8 ∙ joint _
      (homPresℤ· E₁₂ x (pos 8) ∙ eight _)
      (homPresℤ· H₁₂ x (pos 8) ∙ cong (pos 8 ℤ[ J.Z ]·_) t ∙ rUnitℤ· J.Z _)

private
  module U = P.At {A₁₂} {J.Z} (c 12) d H₁₂ 15 using (module Kernel)
  module V = U.Kernel 16 (inverse 15 16 1 1 refl) kernel using (module Cover)
  module W = V.Cover 1 (inverse 15 1 1 0 refl) (λ y → onto (pos 1 ℤ[ J.Z ]· y)) using (equivalence)

odd : GroupEquiv (C 15) Odd.group
odd = compGroupEquiv Axis.chart (invGroupEquiv W.equivalence)

abstract
  hopf : fst H₁₂ (fst (fst (fst odd) fone)) ≡ pos 16 ℤ[ J.Z ]· Twelve.C.generator
  hopf = cong fst (secEq (fst W.equivalence) (fst (fst Axis.chart) fone)) ∙ Axis.marked

  exponent : (x : fst A₁₂) → Period 480 A₁₂ x
  exponent x = multiply A₁₂ x 2 240 ∙ joint _
    (homPresℤ· E₁₂ x (pos 240) ∙ multiply A₁₃ (fst E₁₂ x) 30 8
       ∙ cong (pos 30 ℤ[ A₁₃ ]·_) (eight _) ∙ rUnitℤ· A₁₃ _)
    (homPresℤ· H₁₂ x (pos 240) ∙ Twelve.C.period _)

chart : GroupEquiv Binary.Model Binary.Binary → GroupEquiv Model A₁₂
chart e = compGroupEquiv (CRT.product e odd) (compGroupEquiv Split.equivalence (A.full 480 exponent))

abstract
  thirty-twelve : T.∥ GroupEquiv Model A₁₂ ∥₁
  thirty-twelve = T.map chart Binary.chart
