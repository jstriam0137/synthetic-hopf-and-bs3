{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereAugmentationPrimitive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.GradedSquareSpan as G
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.FiniteResolutionCoefficients as E
import HopfInvariantOne.Geometry.CohomologyLayerComplex as L
import HopfInvariantOne.Geometry.FiniteAdamsLayerExactness as LES
import HopfInvariantOne.Geometry.GeometricSyzygyDual as S

module On {U V : Pointed₀} (q : U →∙ V) (N : ℕ) where
  Ambient = HomAbGroup (coHomRedGr (2 + N) ℤ/2 V) ℤ/2
  AugmentationIdeal : ℕ → Type₀
  AugmentationIdeal d = Σ[ x ∈ coHomRed d ℤ/2 V ] coHomFun∙ d q x ≡ 0ₕ∙ d
  Tests = Σ[ d ∈ ℕ ] Σ[ i ∈ ℕ ] Σ[ p ∈ d + suc i ≡ suc N ] AugmentationIdeal (suc d)
  composite : Tests → coHomRed (2 + N) ℤ/2 V
  composite (d , i , p , x , k) = reduced-degree-map (cong suc p) (SqRed⁺ (suc d) (suc i) x)
  tests : AbGroupHom Ambient (ΠAbGroup {X = Tests} λ _ → ℤ/2)
  tests .fst v t = v .fst (composite t)
  tests .snd = makeIsGroupHom λ v w → refl
  Forms = Group→AbGroup (kerGroup tests) (λ x y → kerGroup≡ tests (AbGroupStr.+Comm (Ambient .snd) (x .fst) (y .fst)))

module At {Y Z : Pointed₀} (h : Y →∙ Z) (N : ℕ) where
  module Q = PointedArrow h using (Cofiber; quotient)
  open On Q.quotient N public
  module Using {W X : Pointed₀} (f : W →∙ X) (g : X →∙ Y)
    (kill : (d : ℕ) → d ≤ suc N → (x : coHomRed d ℤ/2 Y) → coHomFun∙ d g x ≡ 0ₕ∙ d) where
    module Syz = S.At f g h N using (Forms; tests)
    module D (d : ℕ) = L.Differential g h ℤ/2 d using (differential; augmentation-zero)
    private
      module F₂ = AbGroupStr (ℤ/2 .snd)
      square : (d i : ℕ) (p : d + suc i ≡ suc N) (x : coHomRed d ℤ/2 (PointedArrow.Cofiber g)) →
        D.differential (suc N) .fst (reduced-degree-map p (SqRed⁺ d (suc i) x)) ≡
        reduced-degree-map (cong suc p) (SqRed⁺ (suc d) (suc i) (D.differential d .fst x))
      square d i p x = E.layer-differential-degree g h p _ ∙ cong (reduced-degree-map (cong suc p)) (G.SquareMap.commutes (R.layer-map g h) d (suc i) x)
      to : Forms .fst → Syz.Forms .fst
      to m .fst = m .fst
      to m .snd = funExt λ { (d , i , p , x) → cong (m .fst .fst) (square d i p x)
        ∙ funExt⁻ (m .snd) (d , i , p , D.differential d .fst x , D.augmentation-zero d x) }
      back : Syz.Forms .fst → Forms .fst
      back m .fst = m .fst
      back m .snd = funExt λ { (d , i , p , x , k) → PT.rec (F₂.is-set _ _) (λ { (a , e) →
        cong (m .fst .fst) (cong (λ t → reduced-degree-map (cong suc p) (SqRed⁺ (suc d) (suc i) t)) (sym e) ∙ sym (square d i p a))
        ∙ funExt⁻ (m .snd) (d , i , p , a) })
          (LES.Pair.augmentation-exact g h d (kill d (subst (d ≤_) p ≤SumLeft)) x k) }
    equivalence : AbGroupEquiv Forms Syz.Forms
    equivalence .fst = isoToEquiv (iso to back (λ _ → kerGroup≡ Syz.tests refl) (λ _ → kerGroup≡ tests refl))
    equivalence .snd = makeIsGroupHom λ _ _ → kerGroup≡ Syz.tests refl
