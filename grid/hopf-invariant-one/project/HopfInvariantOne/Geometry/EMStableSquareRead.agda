{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EMStableSquareRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.EMCohomologyStableRange as Stable
import HopfInvariantOne.Geometry.SuspensionNormalization as Norm
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)

module Down (X : Pointed₀) where
  private module S (d : ℕ) = LES.Suspension ℤ/2 d using (down; up; up-down; down-up)
  read : Gr.SquareMap (Gr.shift (R.CohomologySquares (Susp∙ (typ X)))) (R.CohomologySquares X)
  read .Gr.SquareMap.component d = S.down d
  read .Gr.SquareMap.commutes d i x =
    cong (λ u → S.down (d + i) .fst (Sq.SqRed⁺ (suc d) i u)) (sym (S.up-down d x))
    ∙ cong (S.down (d + i) .fst) (Sq.SqRed⁺-standard-suspension d i (S.down d .fst x))
    ∙ S.down-up (d + i) (Sq.SqRed⁺ d i (S.down d .fst x))

module At (k : ℕ) where
  private module T = Stable.At k using (A; B; n; counit; top; module Read)
  n = T.n
  read : Gr.SquareMap (Gr.shift (R.CohomologySquares T.B)) (R.CohomologySquares T.A)
  read = Gr.compose (Gr.shift-map (R.pullback T.counit)) (Down.read T.A)
  abstract
    fundamental : Gr.SquareMap.component read n .fst ST.∣ idfun∙ T.B ∣₂ ≡ ST.∣ idfun∙ T.A ∣₂
    fundamental = cong (LES.Suspension.down ℤ/2 n .fst) (cong ST.∣_∣₂ (∘∙-idʳ T.counit ∙ rep))
      ∙ LES.Suspension.down-up ℤ/2 n ST.∣ idfun∙ T.A ∣₂
      where
      rep : T.counit ≡ coHomRedℤ.toSusp-coHomRed {G = ℤ/2} n (idfun∙ T.A)
      rep = →∙Homogeneous≡ (isHomogeneousEM (suc n)) (funExt λ { north → refl ; south → refl ; (merid a i) → refl })

    reflects : (d : ℕ) (bound : suc d ≤ T.top) (v w : coHomRed (suc d) ℤ/2 T.B) →
      Gr.SquareMap.component read d .fst v ≡ Gr.SquareMap.component read d .fst w → v ≡ w
    reflects d bound v w = isoFunInjective (equivToIso (T.Read.equivalence d bound .fst)) v w
