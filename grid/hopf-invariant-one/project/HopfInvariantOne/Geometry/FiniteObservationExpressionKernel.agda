{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteObservationExpressionKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)

module At {X : Pointed₀} (L : EM.EMCoordinates) (obs : EM.Observations X L) where
  module S = EM.Stage obs using (next; projection; projection-null)
  module E = Gr.Expressions (Fin (EM.EMCoordinates.count L)) (EM.EMCoordinates.degree L)
  private
    src = R.CohomologySquares X
    dst = R.CohomologySquares S.next
    module H (n : ℕ) = AbGroupStr (coHomRedGr n ℤ/2 S.next .snd)
    q = S.projection
  observations : E.Generators src
  observations j = ST.∣ obs j ∣₂
  private
    obs′ : E.Generators dst
    obs′ j = coHomFun∙ _ q (observations j)
    generator-null : (j : Fin (EM.EMCoordinates.count L)) → obs′ j ≡ 0ₕ∙ (EM.EMCoordinates.degree L j)
    generator-null j = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) (funExt λ x i → x .snd i j))
    all-null : {n : ℕ} (t : E.Term n) → E.evaluate dst obs′ t ≡ H.0g n
    all-null E.zero-term = refl
    all-null (E.generator j) = generator-null j
    all-null {n} (E.sum v w) = cong₂ (H._+_ n) (all-null v) (all-null w) ∙ H.+IdR n (H.0g n)
    all-null (E.square {k} i v) = cong (SqRed⁺ {A = S.next} k i) (all-null v) ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = S.next} k i .snd)
  abstract
    kills : {n : ℕ} (t : E.Term n) → coHomFun∙ n q (E.evaluate src observations t) ≡ H.0g n
    kills t = E.map-evaluation (R.pullback q) observations t ∙ all-null t
