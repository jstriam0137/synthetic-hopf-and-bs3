{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFifthImage where

-- Precomposing a lift of the twelfth class with η realizes the
-- nonzero correction on S¹¹. The binary E₅-image loses a factor two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period)
open import ThreeByThree using (send)
open import FiniteKernelLift using (Family)
open import KernelLabels using (Reach)
open import ThirteenUpperCharts using (twenty-four-eleven; module OnEleven)
open import SixHopfParity using (module L)
open import LowProducts using (η)
open import MuProduct using (module Right)
open import SeventeenSixExponent using (module Twelve)
open import EighteenSixExact using (A₅; A₆; c₅; c₆; Y; E₅; H; module On; finite)
open import BinaryBounds using (Upper; Image; module Along)
import SixteenFifthMono as Prev
import SixJames
import BinaryReach
open IsGroupHom

private
  e = twenty-four-eleven
  v = fst e
  start : GroupHom (C 2) ((C 2 ⊕ C 3) ⊕ C 2)
  start = (λ i → (fzero , fzero) , i) , makeIsGroupHom (λ _ _ → refl)
  edge : GroupHom (C 2) Y
  edge = compGroupHom start (GroupEquiv→GroupHom e)

family : Family 2 (fst Y)
family = fst edge , λ {i} {j} q → cong snd (sym (retEq v (fst start i))
    ∙ cong (invEq v) q ∙ retEq v (fst start j))

module OnSix (h : SixJames.James) (p : SixJames.Agreement h) where
  private
    abstract
      hit : (i : Fin 2) → isInIm (H h) (fst edge i)
      hit (zero , tt) = T.∣ GroupStr.1g (snd A₆) , pres1 (snd (H h)) ∙ sym (pres1 (snd edge)) ∣₁
      hit (suc zero , tt) = T.map (λ { (v , t) → fst (Right.by-η (S₊∙ 6) 20) v ,
        L.Right.natural 22 21 (η 19) h v ∙ cong (fst (Right.by-η (S₊∙ 11) 20)) t
          ∙ sym OnEleven.correction }) (Prev.At.surjective h p Twelve.generator)

  abstract
    reach : (i : Fin 2) → Reach (H h) (fst family i)
    reach i = BinaryReach.lift c₆ (H h) 1 _ (send {n = 2} edge i (period 1 1 i)) (hit i) finite

  abstract
    image : Upper {A₆} 32 c₆ → Image 16 c₅ E₅
    image small = Along.factor c₅ c₆ E₅ (H h) (On.annihilate h p) 1 16 small family reach
