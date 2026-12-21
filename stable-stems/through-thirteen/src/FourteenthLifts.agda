{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthLifts where

-- The three highest suspensions below the fourteenth stable stem.
-- The η and η² attaching maps are detected by the James coordinates
-- one sphere below, already marked in the previous stem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableSecond using (second-stem; second-stem-at-one)
open IsGroupHom
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import ThirteenJames hiding (module Twelve)
open import ThirteenColumns renaming (zero to invisible)
import WhiteheadReadout as W
import ZetaTail
import JamesSuspension as J
import HopfKernel.Brunerie as Whitehead
import SquareOrder

module Twelve = J.Next 10 23
module Thirteen = J.Next 11 24
module Fourteen = J.Next 12 25
module Fifteen = Whitehead.Critical 13

private
  module A = Chart 23 Ten.Z (third-stem 14)
  module Z = ZetaTail.Column (compGroupHom D₁₂.attaching H₁₂) 1 (second-stem 19)

  abstract
    high-zero : (x : fst A₁₂) → isInKer E₁₂ x → isInKer H₁₂ x
    high-zero x p = T.rec (S.squash₂ _ _) (λ { (v , q) → cong (fst H₁₂) (sym q)
      ∙ Z.zero (cong (fst H₁₂) low-column ∙ Eleven.suspends c₁₁) v })
      (D₁₂.preimage (9 , refl) (8 , refl) x p)

abstract
  -- The two unstable Whitehead composites have exact order two.
  nonzero₁₃ : ¬ isInKer D₁₃.attaching (fst (fst (first 22)) (1 , tt))
  nonzero₁₃ p = W.TwoCases.live (second-stem 17)
    (sym high ∙ high-zero c₁₂ (sym high-column ∙ p))

  nonzero₁₂ : ¬ isInKer D₁₂.attaching (fst (fst (second-stem 19)) (1 , tt))
  nonzero₁₂ p = snotz (A.detect 12 (sym low ∙ invisible c₁₁ (sym low-column ∙ p)))

  injective₁₃ : isInjective D₁₃.attaching
  injective₁₃ x p = Sum.rec (λ z → z) (λ q → Empty.rec
    (nonzero₁₃ (cong (fst D₁₃.attaching) (sym q) ∙ p))) (W.TwoCases.cases (first 22) x)

  injective₁₂ : isInjective D₁₂.attaching
  injective₁₂ x p = Sum.rec (λ z → z) (λ q → Empty.rec
    (nonzero₁₂ (cong (fst D₁₂.attaching) (sym q) ∙ p))) (W.TwoCases.cases (second-stem 19) x)

  twelve : isSurjective Twelve.E
  twelve = Twelve.InRange.onto (9 , refl) (8 , refl) injective₁₂

  thirteen : isSurjective Thirteen.E
  thirteen = Thirteen.InRange.onto (11 , refl) (10 , refl) injective₁₃

  fourteen : isSurjective Fourteen.E
  fourteen = Fourteen.InRange.onto (13 , refl) (12 , refl)
    (J.Integral.injective 26 Fourteen.J.W.w (SquareOrder.EvenSquare.On.infinite 12 tt))

  through : isSurjective (iterate 25 11 4)
  through = compSurjective Twelve.E (iterate 26 12 3) twelve
    (compSurjective Thirteen.E (iterate 27 13 2) thirteen
      (compSurjective Fourteen.E Fifteen.E fourteen Fifteen.suspension-onto))
