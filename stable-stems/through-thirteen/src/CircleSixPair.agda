{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleSixPair where

-- The factor 6 in the degree-twelve integral cohomology group is
-- also the absolute degree of the attachment above the eleven-cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.HITs.Sn using (S₊; ptSn)
import Cubical.HITs.Pushout as P
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; invGroupIso)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (D₁; D₅; encode; ninth; tenth)
open import StemSeven.JamesPowers using (mul; W)
open import NineJamesCoefficient using (D₆)
open import NineJamesPowers using (sixth)
open import CircleWordOrder using (module Step; twelve)
import StemSeven.WordDerivative as D
import StemSeven.MiddleOrder as Order
import SevenReflection as S
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import SevenIncidence using (Long)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.CellChain as Cells
open PlusBis
open IsGroupHom

private
  pull : (n : ℕ) → GroupIso (coHomGr n W) (coHomGr n L)
  pull n = coHomIso n (equivToIso encode)
  shift = compGroupIso (invGroupIso (pull 11)) (compGroupIso (D.On.shift 9) (pull 9))

  abstract
    eleven : (x : coHom 11 L) → x ≡ 0ₕ 11
    eleven x = sym (Iso.ret (fst shift) x)
      ∙ cong (Iso.inv (fst shift)) (ninth _) ∙ pres1 (snd (invGroupIso shift))

    six : D₅ ⌣ D₁ ≡ mul 6 D₆
    six = gradedComm-⌣ 10 2 D₅ D₁
      ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₅))
        (isSetℕ _ _ (+'-comm 2 10) refl)
      ∙ transportRefl _ ∙ sixth (fst encode)

  module Cohomology = Step 10 4 D₅ D₆ eleven tenth twelve six

  point : (n : ℕ) → Dim.Dimension ℓ-zero n Unit
  point 0 = Dim.unit
  point (suc n) = Dim.weaken (point n)

  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    Dim.Dimension ℓ-zero n X → Dim.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = Dim.pushout n (λ _ → tt) a (Dim.sphere n) (point (suc n)) (Dim.weaken d)

module On (s : Long) where
  open Long s
  open Enhanced e using (t; a₈; a₉; a₁₀)
  module Read = S.On s
  private
    abstract
      ten : Dim.Dimension ℓ-zero 10 (P.cofib a₉)
      ten = attach 9 a₉ (attach 8 a₈ (Cells.On.dim t))

  open Order.On 9 a₁₀ ten a₁₁ (attach 10 a₁₀ ten) a₁₂ r₁₂ e₁₂
    Read.to-R Read.covers 4 Cohomology.equivalence Cohomology.annihilate public using (pointed)
