{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeShiftedCornerVertex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Corner
import HopfInvariantOne.Geometry.StrictLongSmashSpan as Strict
import HopfInvariantOne.Geometry.StaircaseLengthTwoCorners as Two
import HopfInvariantOne.Continuation.ProductCornerWindow as Window

module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) where
  private
    grid = Smash.smashGrid X Y f g
    later = Smash.smashGrid X (λ j → Y (suc j)) f (λ j → g (suc j))
    module S = Stair.Construction grid
    module A = Corner.At X (λ j → Y (suc j)) f (λ j → g (suc j)) 1 0
    module T = Two.At later 1 0
    module C = Window.At grid
    module B = Strict.Chain (f 1) (f 2) (g 1) (g 2)
    m = A.middle
    h = A.N.J.U.left
    k = C.corner 2
    gg = g 1 ∘∙ g 2
  rebase : (typ (Y 1) , gg .fst (pt (Y 3))) →∙ Y 1
  rebase = (λ y → y) , gg .snd
  vertex : X 3 ⋀∙ Y 1 →∙ S.Stair 4 0 0
  vertex = S.tail 3 0 0 ∘∙ (S.tail 2 1 0 ∘∙ (S.tail 1 2 0 ∘∙ S.first 1 3 0))
  native = (k ∘∙ m) ∘∙ h
  private
    via = k ∘∙ (T.right-vertex ∘∙ B.left)
    reduction : native ≡ via
    reduction = ∘∙-assoc k m h ∙ cong (k ∘∙_) (cong fst A.glues)
  abstract
    reads : (R : AbGroup ℓ-zero) (d : ℕ) (u : coHomRed d R (S.Stair 4 0 0)) →
      coHomFun∙ d native u ≡ coHomFun∙ d (vertex ∘∙ (idfun∙ (X 3) ⋀→∙ rebase)) u
    reads R d u = cong (λ j → coHomFun∙ d j u) reduction ∙ proof u
      where
      proof : (z : coHomRed d R (S.Stair 4 0 0)) → coHomFun∙ d via z ≡
        coHomFun∙ d (vertex ∘∙ (idfun∙ (X 3) ⋀→∙ rebase)) z
      proof = ST.elim (λ _ → ST.isSetPathImplicit) λ θ →
        cong ST.∣_∣₂ (⋀→∙Homogeneous≡ (isHomogeneousEM d) (λ x y → refl))
