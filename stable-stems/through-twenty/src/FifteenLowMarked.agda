{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenLowMarked where

-- Untruncated integral charts on the bottom three spheres.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import ThirteenLow using (module Hopf)
open import UnstableClient using (quaternionic)
open import FifteenCirclePrimes using (G)

private module FifteenThirdIntegral where
  -- The bottom three groups on the fifteenth diagonal. All three
  -- prime coordinates in the integral chart are the actual inclusions.
  open import Cubical.Data.Fin.Base using (fzero; fone)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupEquiv; makeIsGroupHom; GroupIso→GroupEquiv)
  open import StemSeven.TorsionTransfer using (inverse)
  import StemSeven.CoprimeSplit as CRT
  open import ChosenCharts using (C; _⊕_)
  open import FifteenThirdExponent public using (exponent)
  open import FifteenThirdBinary using (comm)
  import TwelfthIntegral
  import FifteenThirdBinary as Two
  import FifteenThird as Three
  import FifteenCircleFive as Five
  open IsGroupHom

  P = C 2 ⊕ C 3 ⊕ C 5

  private
    module A = GroupStr (snd G)
    module M = CRT.On G comm using (module Split; full)
    module E = M.Split 2 15 (inverse 2 15 1 7 refl) using (equivalence)
    module F = M.Split 3 5 (inverse 3 5 2 3 refl) using (equivalence)
    A₇ = π'Gr 18 (S₊∙ 7)
    clear : isProp (fst A₇)
    clear = isContr→isProp TwelfthIntegral.seven

    include : GroupEquiv G (A₇ ⊕ G)
    include = GroupIso→GroupEquiv (iso (λ x → 1π' 19 , x) snd
      (λ { (v , x) → ≡-× (clear _ v) refl }) (λ x → refl)
      , makeIsGroupHom (λ _ _ → ≡-× (clear _ _) refl))

  module Mark (three : GroupEquiv (C 3) Three.Primary.group)
    (five : GroupEquiv (C 5) Five.Primary.group) where
    chart : GroupEquiv P G
    chart = compGroupEquiv (CRT.product Two.chart
      (compGroupEquiv (CRT.product three five) F.equivalence))
      (compGroupEquiv E.equivalence (M.full 30 exponent))

    abstract
      binary : fst (fst chart) (fone , fzero , fzero) ≡ fst (fst (fst Two.chart) fone)
      binary = cong (fst (fst (fst Two.chart) fone) A.·_)
        (cong₂ A._·_ (cong fst (pres1 (snd three))) (cong fst (pres1 (snd five))) ∙ A.·IdL _)
        ∙ A.·IdR _

      ternary : fst (fst chart) (fzero , fone , fzero) ≡ fst (fst (fst three) fone)
      ternary = cong₂ A._·_ (cong fst (pres1 (snd Two.chart)))
        (cong (fst (fst (fst three) fone) A.·_) (cong fst (pres1 (snd five))) ∙ A.·IdR _)
        ∙ A.·IdL _

      fifth : fst (fst chart) (fzero , fzero , fone) ≡ fst (fst (fst five) fone)
      fifth = cong₂ A._·_ (cong fst (pres1 (snd Two.chart)))
        (cong (A._· fst (fst (fst five) fone)) (cong fst (pres1 (snd three))) ∙ A.·IdL _)
        ∙ A.·IdL _

  abstract
    eighteen-three : T.∥ GroupEquiv P G ∥₁
    eighteen-three = T.map2 Mark.chart Three.chart Five.chart

    eighteen-two : T.∥ GroupEquiv P (π'Gr 17 (S₊∙ 2)) ∥₁
    eighteen-two = T.map (λ e → compGroupEquiv e (Hopf.chart 15)) eighteen-three

    nineteen-four : T.∥ GroupEquiv P (π'Gr 18 (S₊∙ 4)) ∥₁
    nineteen-four = T.map (λ e → compGroupEquiv e (compGroupEquiv include (quaternionic 17))) eighteen-three

open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; makeIsGroupHom; GroupIso→GroupEquiv)
open import ChosenCharts using (_⊕_)
open FifteenThirdIntegral public using (P; module Mark)
import TwelfthIntegral
import FifteenCubicMark as Three
import FifteenThirdFiveMark as Five

module Bottom = Mark Three.three Five.chart using (binary; chart; fifth; ternary)
open Bottom public using (binary; ternary)

eighteen-three : GroupEquiv P G
eighteen-three = Bottom.chart

fifth : fst (fst eighteen-three) (fzero , fzero , fone) ≡ Five.value
fifth = Bottom.fifth ∙ Five.at-one

eighteen-two : GroupEquiv P (π'Gr 17 (S₊∙ 2))
eighteen-two = compGroupEquiv eighteen-three (Hopf.chart 15)

private
  A₇ = π'Gr 18 (S₊∙ 7)
  clear : isProp (fst A₇)
  clear = isContr→isProp TwelfthIntegral.seven

  include : GroupEquiv G (A₇ ⊕ G)
  include = GroupIso→GroupEquiv (iso (λ x → 1π' 19 , x) snd
    (λ { (v , x) → ≡-× (clear _ v) refl }) (λ x → refl)
    , makeIsGroupHom (λ _ _ → ≡-× (clear _ _) refl))

nineteen-four : GroupEquiv P (π'Gr 18 (S₊∙ 4))
nineteen-four = compGroupEquiv eighteen-three (compGroupEquiv include (quaternionic 17))
