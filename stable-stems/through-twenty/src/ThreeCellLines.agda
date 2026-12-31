{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeCellLines where

-- The three mod-two cohomology generators of D. Only the bottom
-- class and the integral lift of the top class enter as choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.MooreFundamentalSquare as Moore
open import ThreeCellNormalized using (D; bottom; x; live; r; η₆₀)
open import SeparatedCells using (H; sphere-generator)
import MooreEtaCone as M
import BinaryCellRestriction as Cell
import TopPinchGenerator
import SphereReductionDomain
import HopfReader

open ST using (∣_∣₂)

module I = SphereReductionDomain.At 62
module U = M.At.Over η₆₀ r

private
  module A = Cell.At 61 U.c
  module B = Cell.At 59 M.two using (module Away)
  j = U.A.quotient
  i = M.C.quotient
  module Pin = TopPinchGenerator.At 60 U.c
    (M.Support.vanishes 61 (λ h → <→≢ (1 , refl) (sym h)) (λ h → <→≢ (2 , refl) (sym h)))
    using (generator; pinch)

top : D →∙ I.Z
top = I.i ∘∙ Pin.pinch

first : H 61 D
first = SqRed⁺ 60 1 ∣ x ∣₂

third : H 63 D
third = SqRed⁺ 61 2 first

abstract
  bottom-class : (v : D →∙ I.K 60) → ¬ (∣ v ∘∙ bottom ∣₂ ≡ 0ₕ∙ 60) → ∣ v ∣₂ ≡ ∣ x ∣₂
  bottom-class v nz = A.Away.reflect 58 (<→≢ (2 , refl))
    (B.Away.reflect 58 (<→≢ (0 , refl))
      (cong ∣_∣₂ (∘∙-assoc v j i)
        ∙ sphere-generator 58 ∣ v ∘∙ bottom ∣₂ nz
        ∙ sym (sphere-generator 58 ∣ x ∘∙ bottom ∣₂ live)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc x j i))))

  first-live : ¬ (coHomFun∙ 61 j first ≡ 0ₕ∙ 61)
  first-live z = Moore.At.detects 58 ∣ x ∘∙ j ∣₂
    (λ h → live (cong ∣_∣₂ (sym (∘∙-assoc x j i)) ∙ h))
    (cong ∣_∣₂ (sym (∘∙-assoc (Sq⁺∙ 60 1) x j)) ∙ z)

  first-cases : (y : H 61 D) → T.∥ (y ≡ 0ₕ∙ 61) ⊎ (y ≡ first) ∥₁
  first-cases y = T.map (λ
    { (inl q) → inl (A.Away.inject 59 (<→≢ (1 , refl)) y q)
    ; (inr q) → inr (A.Away.reflect 59 (<→≢ (1 , refl)) q) })
    (Cell.Top.cases 58 M.two (coHomFun∙ 61 j first) (coHomFun∙ 61 j y) first-live
      (Sphere.Initial.other-degree 59 60 (λ h → <→≢ (0 , refl) (sym h)) _)
      (Sphere.Initial.other-degree 59 60 (λ h → <→≢ (0 , refl) (sym h)) _))

  top-class : HopfReader.At.Detects 61 2 62 (suspMap 60 η₆₀) → third ≡ ∣ I.s ∘∙ top ∣₂
  top-class sq = Pin.generator third (U.upper sq first first-live)
    ∙ cong (coHomFun∙ 63 Pin.pinch) (sym I.reads)
    ∙ cong ∣_∣₂ (∘∙-assoc I.s I.i Pin.pinch)

  top-live : HopfReader.At.Detects 61 2 62 (suspMap 60 η₆₀) → ¬ (∣ I.s ∘∙ top ∣₂ ≡ 0ₕ∙ 63)
  top-live sq z = U.upper sq first first-live (top-class sq ∙ z)
