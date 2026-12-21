{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaSigmaComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open import ConeSquareTransfer using (H; EmptyAt)
import CompositeSquares
private off = Sphere.Initial.other-degree

module Compare (V : S₊∙ 25 →∙ S₊∙ 18) (h : S₊∙ 32 →∙ S₊∙ 25) where
  private module C = CompositeSquares.Compare 23 31 V h
  open C public using (a)
  private
    module A = PointedArrow a
    module Z = PointedArrow (suspMap 31 h)

  gap₁₉ : EmptyAt 19 A.Cofiber
  gap₁₉ = C.gap 17 (off 31 16 (<→≢ (14 , refl))) (off 24 17 (<→≢ (6 , refl)))

  gap₂₁ : EmptyAt 21 A.Cofiber
  gap₂₁ = C.gap 19 (off 31 18 (<→≢ (12 , refl))) (off 24 19 (<→≢ (4 , refl)))

  gap₂₅ : EmptyAt 25 A.Cofiber
  gap₂₅ = C.gap 23 (off 31 22 (<→≢ (8 , refl))) (off 24 23 (<→≢ (0 , refl)))

  gap₂₈ : EmptyAt 28 A.Cofiber
  gap₂₈ = C.gap 26 (off 31 25 (<→≢ (5 , refl))) (off 24 26 (λ p → <→≢ (1 , refl) (sym p)))

  abstract
    detects : {k : 8 ≤ 26} → Witness Z.Cofiber 26 8 k → (w : H 26 A.Cofiber) →
      ¬ (coHomFun∙ 26 A.quotient w ≡ 0ₕ∙ 26) → ¬ (SqRed⁺ 26 8 w ≡ 0ₕ∙ 34)
    detects {k} = C.Above.detects (6 , refl)
      (off 17 24 (λ p → <→≢ (6 , refl) (sym p))) (off 17 25 (λ p → <→≢ (7 , refl) (sym p)))
      (off 17 31 (λ p → <→≢ (13 , refl) (sym p))) (off 17 32 (λ p → <→≢ (14 , refl) (sym p)))
      8 {k} refl
