{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenTopAxes where

-- The marked product σ² and the three consecutive binary
-- suspension kernels, from S¹³ through S¹⁵.
open import Cubical.Foundations.Prelude
import Cubical.Data.Sum as Sum
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
import StemThree.TwoPrimaryReadout
import Cubical.Algebra.Group.Properties
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate)
open import FourteenthCorrection using (A₁₃)
open import FourteenthLifts using (module Thirteen; module Fourteen)
open import FourteenthOctonion using (post; module C; mark)
import MarkedSigmaSquare as Product
import BinaryWhiteheadColumn as P
import FifteenSquareMark as F
open IsGroupHom

A₁₄ = π'Gr 27 (S₊∙ 14)
A₁₅ = F.G
E₁₃ = Thirteen.E
E₁₄ = Fourteen.E
E₁₅ = F.E
σ²₈ = fst post C.generator
σ²₁₃ = fst (iterate 21 7 5) σ²₈
σ²₁₄ = fst E₁₃ σ²₁₃
σ²₁₅ = fst E₁₄ σ²₁₄

module Q₁₃ = P.Column (second-stem 21) Thirteen.Current.attaching E₁₃
  Thirteen.Current.killed (Thirteen.Current.preimage (10 , refl) (9 , refl))
module Q₁₄ = P.Column (first 24) Fourteen.Current.attaching E₁₄
  Fourteen.Current.killed (Fourteen.Current.preimage (12 , refl) (11 , refl))

private
  module X = GroupStr (snd A₁₅)
  twice = Torsion.scale A₁₅ (π'-comm 27 {A = S₊∙ 15}) 2

  abstract
    lift-two : (x : fst A₁₅) → isInKer E₁₅ x → Period 2 A₁₅ x
    lift-two x p = T.rec (X.is-set _ _) (λ { (z , a) →
      cong (fst twice) (sym a) ∙ homPresℤ· twice F.square z
      ∙ cong (z ℤ[ A₁₅ ]·_) F.twice-square ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· A₁₅ z })
      (F.Critical.kernel→multiple x p)

abstract
  stabilizes : fst E₁₅ σ²₁₅ ≡ Product.value
  stabilizes = mark

  fourth : Period 4 A₁₅ σ²₁₅
  fourth = StemThree.TwoPrimaryReadout.multiply A₁₅ σ²₁₅ 2 2 ∙ lift-two _
    (homPresℤ· E₁₅ σ²₁₅ (pos 2) ∙ cong (pos 2 ℤ[ F.Stable ]·_) stabilizes ∙ Product.twice-σ²)

private
  module M₁₄ = Q₁₄.At 4 σ²₁₄ fourth
  module M₁₃ = Q₁₃.At 8 σ²₁₃ M₁₄.doubled
eight = M₁₄.doubled
sixteen = M₁₃.doubled
Live = ¬ (pos 8 ℤ[ A₁₃ ]· σ²₁₃ ≡ 1π' 27)

module With (live : Live) where
  abstract
    nonzero : ¬ (pos 4 ℤ[ A₁₄ ]· σ²₁₄ ≡ 1π' 28)
    nonzero p = live (StemThree.TwoPrimaryReadout.multiply A₁₃ σ²₁₃ 2 4
      ∙ Q₁₃.two _ (homPresℤ· E₁₃ σ²₁₃ (pos 4) ∙ p))

    first-mark : pos 4 ℤ[ A₁₄ ]· σ²₁₄ ≡ Q₁₄.w
    first-mark = M₁₄.mark nonzero

    second-mark : pos 8 ℤ[ A₁₃ ]· σ²₁₃ ≡ Q₁₃.w
    second-mark = M₁₃.mark live

    first-live : ¬ (Q₁₄.w ≡ 1π' 28)
    first-live = M₁₄.live nonzero

    second-live : ¬ (Q₁₃.w ≡ 1π' 27)
    second-live = M₁₃.live live

private
  module A = GroupStr (snd A₁₅)
  module B = GroupStr (snd F.Stable)
  module Law (x : fst A₁₅) (p : fst E₁₅ x ≡ Product.value) (h : F.Live) where
    difference = x A.· A.inv F.half
    abstract
      vanishing : isInKer E₁₅ difference
      vanishing = pres· (snd E₁₅) x (A.inv F.half)
        ∙ cong₂ B._·_ p (presinv (snd E₁₅) F.half ∙ cong B.inv (F.At.mark h))
        ∙ B.·InvR _
      formula : pos 2 ℤ[ A₁₅ ]· x ≡ F.square
      formula = Cubical.Algebra.Group.Properties.GroupTheory.·CancelR A₁₅ (A.inv F.square)
        (cong (fst twice x A.·_) (sym (presinv (snd twice) F.half ∙ cong A.inv F.twice))
          ∙ sym (pres· (snd twice) _ _) ∙ lift-two difference vanishing ∙ sym (A.·InvR F.square))

abstract
  top : F.Live → pos 2 ℤ[ A₁₅ ]· σ²₁₅ ≡ F.square
  top = Law.formula σ²₁₅ stabilizes

abstract
  detects-square : Live → F.Live
  detects-square live p = T.rec Cubical.Data.Empty.isProp⊥ (λ { (z , a) →
    With.nonzero live (StemThree.TwoPrimaryReadout.multiply A₁₄ σ²₁₄ 2 2
      ∙ Q₁₄.two _ (homPresℤ· E₁₄ σ²₁₄ (pos 2) ∙ sym a
        ∙ cong (z ℤ[ A₁₅ ]·_) p ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· A₁₅ z)) })
    (F.Critical.kernel→multiple (pos 2 ℤ[ A₁₅ ]· σ²₁₅)
      (homPresℤ· E₁₅ σ²₁₅ (pos 2) ∙ cong (pos 2 ℤ[ F.Stable ]·_) stabilizes ∙ Product.twice-σ²))
