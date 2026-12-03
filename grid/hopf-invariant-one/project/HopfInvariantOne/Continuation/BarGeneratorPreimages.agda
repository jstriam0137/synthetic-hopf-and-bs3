{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BarGeneratorPreimages where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
import Cubical.Data.FinData.Base as F
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteBooleanCharacterLifting as Lift
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.ActualBarFinitePoints as Points

module At (range : Grading.Cutoffs) (n d : ℕ) {A B : AbGroup ℓ-zero}
  (f : AbGroupHom A B) (two : (a : A .fst) → AbGroupStr._+_ (A .snd) a a ≡ AbGroupStr.0g (A .snd)) where

  private
    module P = Points.At range n d
    module L = Lift.At f two
    G = Bar.In.B range d n
    bit : (b : Bool) → AbGroupStr._+_ (Scalars .snd) b b ≡ false
    bit false = refl
    bit true = refl
    double : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)
    double x = sym (retEq (P.chart .fst) _) ∙ cong (invEq (P.chart .fst))
      (IsGroupHom.pres· (P.chart .snd) x x ∙ funExt (λ i → bit (P.at i .fst x)) ∙ sym (IsGroupHom.pres1 (P.chart .snd)))
      ∙ retEq (P.chart .fst) _

  preimages : (v : AbGroupHom G B) → ((x : G .fst) → isInIm f (v .fst x)) → PT.∥ L.LinearPreimage G v ∥₁
  preimages v pointwise = PT.rec PT.squash₁ (λ order → indexed (FinData≃SumFin ∙ₑ invEquiv order)) (P.finite .snd)
    where
    indexed : F.Fin (P.finite .fst) ≃ P.Index → PT.∥ L.LinearPreimage G v ∥₁
    indexed e = L.choose (P.finite .fst) G P.finite-bar double (λ i → P.at (e .fst i)) separate v pointwise
      where
      separate : (x y : G .fst) → ((i : F.Fin (P.finite .fst)) → P.at (e .fst i) .fst x ≡ P.at (e .fst i) .fst y) → x ≡ y
      separate x y eq = sym (retEq (P.chart .fst) x) ∙ cong (invEq (P.chart .fst))
        (funExt λ i → let p = secEq e i in sym (cong (P.chart .fst .fst x) p)
          ∙ eq (invEq e i) ∙ cong (P.chart .fst .fst y) p) ∙ retEq (P.chart .fst) y
