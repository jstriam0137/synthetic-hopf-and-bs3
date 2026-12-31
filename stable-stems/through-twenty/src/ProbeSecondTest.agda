{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeSecondTest where

-- On the base, the only possible relation in degree 52
-- comes from Sq¹ applied to the third column. This class vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open IsGroupHom

open import ChosenProbe using (c; reads)
open import PointwiseProbeNull using (module P)
import ProbeCalibratedSpace
import ProbeChosenIntegral
open import TowerProbeComparison using (module I)
open import ProbeComparisonProduct using (_∧c_)
import ProbeComparisonRange as Range
import ProbePlusComparison
import ProbeComparisonProduct
import TowerProbeComparison as Base

open P using (U⁺; project)
module Actual = ProbeCalibratedSpace.Using ProbeChosenIntegral.chosen using (q; third; along-third; module From)
module A = Actual.From U⁺ project using (W; f; π; r; D; to-X; to-U)
open A using (f; r; to-U)
private module Q = ProbePlusComparison.On (c , reads) using (module At; base)
open import Cubical.Data.Sum.Base using (inl; inr)
open import ProbeMatchClasses using (X; V; fourth) renaming (r to r₀)
import ProbeMatchReduction as R
import TowerProbeBaseKernel
open import ProbeSecondParameter using (first; module L; cover; module F)
open import ProbeBeforeSeven using (Y)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
import ProbeComparisonRanks
import SingleEMBasis
open import ProbeR43Primary using (source)
private
  module K₀ = TowerProbeBaseKernel.From (c , reads) using (onto52; onto53)
  module D = ProbeComparisonProduct.Split 52 (28 , refl) {U⁺} {I.Z} Q.base Range.integral using (l; p)
  Rest = Product∙ (K 53) (K 59)
  h : isConnected 54 (typ Rest)
  h = isConnectedEM 53 ∧c isConnectedSubtr 54 6 (isConnectedEM 59)
  module S = ProbeComparisonProduct.Split 52 (28 , refl) {K 51} {Rest}
    (isConnectedSubtr 42 10 (isConnectedEM 51)) (isConnectedSubtr 42 12 h) using (combine; l; p; q; r)
  j = f ∘∙ D.l

  abstract
    base : ∣ S.p ∘∙ j ∣₂ ≡ ∣ X ∣₂
    base = T.rec (squash₂ ∣ S.p ∘∙ j ∣₂ ∣ X ∣₂) eq Actual.along-third
      where
      eq : Actual.third ≡ Base.column 3 → ∣ S.p ∘∙ j ∣₂ ≡ ∣ X ∣₂
      eq p = cong ∣_∣₂ (→∙Homogeneous≡ {f∙ = S.p ∘∙ j} {g∙ = X}
          (isHomogeneousEM {G = ℤ/2} 51) (funExt λ u →
          cong (λ z → fst z (fst A.to-X (fst D.l u))) p
          ∙ cong (_+ₖ_ {G = ℤ/2} {n = 51} (fst X u)) (snd (Sq⁺∙ 47 4 ∘∙ I.s)) ∙ rUnitₖ {G = ℤ/2} 51 (fst X u)))

    below-line : (x : fst (H (K 51) 52)) → coHomFun∙ 52 (S.p ∘∙ j) x ≡ 0ₕ∙ 52
    below-line x = T.rec (squash₂ (coHomFun∙ 52 (S.p ∘∙ j) x) (0ₕ∙ 52)) (λ where
      (inl p) → cong (coHomFun∙ 52 (S.p ∘∙ j)) p ∙ pres1 (snd (coHomHom∙ 52 (S.p ∘∙ j)))
      (inr p) → cong (coHomFun∙ 52 (S.p ∘∙ j)) p ∙ cong ∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl)
        ∙ cong (SqRed⁺ 51 1) base ∙ first)
      (ProbeComparisonRanks.one (SingleEMBasis.Window.generate 50 1 (49 , refl)) x)

    zero-on-left : (y : fst (H Y 52)) → coHomFun∙ 52 j y ≡ 0ₕ∙ 52
    zero-on-left y = cong (coHomFun∙ 52 j)
      (S.combine y ∙ cong (coHomFun∙ 52 S.p (coHomFun∙ 52 S.l y) +ₕ∙_) (cong (coHomFun∙ 52 S.q)
        (ProbeComparisonProduct.below Rest 52 h (coHomFun∙ 52 S.r y))
        ∙ pres1 (snd (coHomHom∙ 52 S.q))) ∙ AbGroupStr.+IdR (snd (H Y 52)) _)
      ∙ F.compose j S.p (coHomFun∙ 52 S.l y) ∙ below-line (coHomFun∙ 52 S.l y)

abstract
  mono : isInjective (coHomHom∙ {G = ℤ/2} 52 to-U)
  mono x e = T.rec (squash₂ x (0ₕ∙ 52)) (λ { (v , t) →
    sym (F.compose D.l D.p x ∙ F.homotopy (D.p ∘∙ D.l) (idfun∙ U⁺) (λ _ → refl) x ∙ F.identity U⁺ x) ∙ cong (coHomFun∙ 52 D.l) (sym t)
      ∙ F.compose D.l f v ∙ zero-on-left v })
    (L.from-target (coHomFun∙ 52 D.p x) (F.compose r D.p x ∙ e))

  cover₂ : isSurjective (coHomHom∙ {G = ℤ/2} 52 project)
  cover₂ = Q.At.cover 52 8 refl (29 , refl) K₀.onto52

  cover₃ : isSurjective (coHomHom∙ {G = ℤ/2} 53 project)
  cover₃ = Q.At.cover 53 7 refl (28 , refl) K₀.onto53

  from-source : isSurjective (coHomHom∙ {G = ℤ/2} 52 source)
  from-source x = T.rec T.squash₁ (λ { (v , p) → T.map
    (λ { (z , e) → z , F.homotopy source (project ∘∙ to-U) (λ _ → refl) z ∙ sym (F.compose to-U project z) ∙ cong (coHomFun∙ 52 to-U) e ∙ p })
    (cover₂ v) }) (cover x)
