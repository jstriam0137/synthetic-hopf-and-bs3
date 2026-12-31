{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFifthIntegral where

-- Both binary directions and the third and fifth primary inclusions
-- in the integral chart at the fifth sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fzero; fone)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
import StemSeven.CoprimeSplit as CRT
open import ChosenCharts using (C; _⊕_)
open import FifteenFifthInclusion using (A₅)
open import FifteenFifthExponent using (module Primary; c; module At)
open import OddGraph15 using (E²)
open import MultipleLift using (Divides)
open import KleinKernel using (Klein)
import FifteenFifthBinary as Two
import FifteenFifth as Three
open IsGroupHom

G = A₅
P = Klein ⊕ C 3 ⊕ C 5

private
  module A = GroupStr (snd G)
  module M = CRT.On G c using (module Split; full)
  module E = M.Split 2 15 (inverse 2 15 1 7 refl) using (equivalence)
  module F = M.Split 3 5 (inverse 3 5 2 3 refl) using (equivalence)
module Mark (d : Divides 5 (E² 0)) (binary : GroupEquiv Klein Two.Primary.group)
  (three : GroupEquiv (C 3) Three.Primary.group)
  (five : GroupEquiv (C 5) Primary.group) where
  chart : GroupEquiv P G
  chart = compGroupEquiv (CRT.product binary
    (compGroupEquiv (CRT.product three five) F.equivalence))
    (compGroupEquiv E.equivalence (M.full 30 (At.exponent d)))

  abstract
    first : (i : fst Klein) → fst (fst chart) (i , fzero , fzero) ≡ fst (fst (fst binary) i)
    first i = cong (fst (fst (fst binary) i) A.·_)
      (cong₂ A._·_ (cong fst (pres1 (snd three))) (cong fst (pres1 (snd five))) ∙ A.·IdL _)
      ∙ A.·IdR _

    ternary : fst (fst chart) ((fzero , fzero) , fone , fzero) ≡ fst (fst (fst three) fone)
    ternary = cong₂ A._·_ (cong fst (pres1 (snd binary)))
      (cong (fst (fst (fst three) fone) A.·_) (cong fst (pres1 (snd five))) ∙ A.·IdR _)
      ∙ A.·IdL _

    fifth : fst (fst chart) ((fzero , fzero) , fzero , fone) ≡ fst (fst (fst five) fone)
    fifth = cong₂ A._·_ (cong fst (pres1 (snd binary)))
      (cong (A._· fst (fst (fst five) fone)) (cong fst (pres1 (snd three))) ∙ A.·IdL _)
      ∙ A.·IdL _

abstract
  twenty-five : Divides 5 (E² 0) → T.∥ GroupEquiv P A₅ ∥₁
  twenty-five d = T.rec T.squash₁ (λ u → T.map2 (Mark.chart d u) Three.chart (At.chart d)) Two.chart
