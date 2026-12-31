{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenFromFive where

-- The two James fibres and finite generation settle the exponent on S⁷.
-- One suspension test on S⁵ then gives all three middle charts.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module SixteenSevenImage where
  -- The σ′μ₁₄ axis dies upon double suspension, so S⁷ contributes
  -- no new image at S⁹, without any injectivity hypothesis at S⁵.
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import SevenRestriction using (encode; u; letter; one)
  open import SixteenSevenAxis using (module Cup; point; Y)
  open import ThreeByThree using (Period)
  open import SixteenSixExponent using (A₇; Previous)
  open import SixteenSixImage using (E⁴; descend)
  open import SevenEvenComposite using (E²; B)
  import SixteenSevenExact as High
  import SixteenSevenAxis as Axis
  import SevenFibreHopf as J
  import TenthComplete as Ten
  import ProjectedBinarySplit
  open IsGroupHom

  private
    module A = GroupStr (snd A₇)
    module P = GroupStr (snd B)
    module U = GroupStr (snd Y)
    module With (exp : Previous) (bound : (x : fst A₇) → Period 2 A₇ x)
      (j : Cup.James) (a : Cup.Agreement encode u j) where
      g = J.H j 21
      module Given (v : fst A₇) (q : fst g v ≡ point) (dead : isInKer E² v) where
        module L = ProjectedBinarySplit.At (π'-comm 21 {A = S₊∙ 7}) g (Ten.stable 1) v (bound v) q
        abstract
          vanishes : (x : fst A₇) → isInIm L.out (fst g x) → isInIm E⁴ (fst E² x)
          vanishes x = T.rec T.squash₁ (λ { (k , t) → obtain x (fst L.line k) t
            (homPresℤ· E² v (pos (fst k))
              ∙ cong (pos (fst k) ℤ[ B ]·_) dead ∙ rUnitℤ· B (pos (fst k))) })
            where
            obtain : (x y : fst A₇) → fst g y ≡ fst g x → isInKer E² y → isInIm E⁴ (fst E² x)
            obtain x y t d = T.rec T.squash₁ (λ { (z , p) → subst (isInIm E⁴)
              (cong (fst E²) p ∙ pres· (snd E²) (A.inv y) x ∙ cong (P._· fst E² x)
                (presinv (snd E²) y ∙ cong P.inv d ∙ GroupTheory.inv1g B)
              ∙ P.·IdL _) (descend exp z) })
              (High.At.exact j a _ (bound (A.inv y A.· x))
                (pres· (snd g) (A.inv y) x ∙ cong (U._· fst g x)
                   (presinv (snd g) y ∙ cong U.inv t) ∙ U.·InvL _))

          factors : (x : fst A₇) → isInIm E⁴ (fst E² x)
          factors x = vanishes x (L.cover x (bound x))

      abstract
        factors : (x : fst A₇) → isInIm E⁴ (fst E² x)
        factors x = T.rec T.squash₁ (λ b →
          Given.factors (fst b) (fst (snd (snd b))) (snd (snd (snd b))) x) (Axis.At.witness j a)

  abstract
    factors : Previous → ((x : fst A₇) → Period 2 A₇ x) → (x : fst A₇) → isInIm E⁴ (fst E² x)
    factors exp bound x = T.rec T.squash₁ (λ a → With.factors exp bound (fst a) (snd a) x)
      (Cup.extension encode one u letter)

open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; invGroupEquiv; GroupEquivDirProd)
open import ChosenCharts using (C; _⊕_)
open import ElevenStability using (eleven)
open import SixteenSixExact using (A₆; E₅)
open import SixteenSixExponent using (A₇; Up)
open import SixteenSixImage using (E⁴)
open import SevenEvenComposite using (E²)
open import SixteenEntrance using (module Five; bound)
open import SixteenEightChart using (A₈; K; P; Q)
open import SixteenLowCharts using (twenty-one-five)
import SixteenSevenExponent as X
module I = SixteenSevenImage
import SixteenSixKernel
import SixteenSixImage
import SixteenEightChart
import SixteenOddComplete
import FourteenSevenEleven
import FifteenMiddle
import ElevenComplete

private
  module A = X.At.With Five.exponent bound
    FourteenSevenEleven.twenty-one-seven FifteenMiddle.twenty-two-seven SixteenOddComplete.seven
  module B = SixteenSixKernel.At Five.exponent

abstract
  exponent : X.Bound
  exponent = A.exponent

  image : (x : fst A₇) → isInIm E⁴ (fst E² x)
  image = I.factors Five.exponent exponent

  recover : isInjective E₅ → isInjective Up
  recover = B.mono

module Given (mono : isInjective E₅) where
  private module F = SixteenEightChart.At Five.exponent mono exponent T.∣ twenty-one-five ∣₁

  abstract
    twenty-two-six : T.∥ GroupEquiv (C 504 ⊕ K) A₆ ∥₁
    twenty-two-six = T.map2 (λ e f → compGroupEquiv (GroupEquivDirProd e twenty-one-five) f)
      (ElevenComplete.Along.cyclic (invGroupEquiv eleven))
      (SixteenSixImage.split Five.exponent mono)

    twenty-three-seven : T.∥ GroupEquiv Q A₇ ∥₁
    twenty-three-seven = F.twenty-three-seven

    twenty-four-eight : T.∥ GroupEquiv (P ⊕ Q) A₈ ∥₁
    twenty-four-eight = F.twenty-four-eight
