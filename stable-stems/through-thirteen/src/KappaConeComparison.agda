{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaConeComparison where

module Lower where
  -- The three cells have dimensions 18, 20 and 24. The two adjacent
  -- attaching maps are detected by Sq² and Sq⁴, respectively.
  open import Cubical.Foundations.Prelude hiding (Lift; lower)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; pred-≤-pred; ¬-<-zero; <→≢)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import ConeSquareTransfer using (H; Detects; module Pair; bottom; restrict; transfer)
  import FourCell

  private
    Vanishes : ℕ → Pointed₀ → Type₀
    Vanishes n A = (x : H n A) → x ≡ 0ₕ∙ n

    off = Sphere.Initial.other-degree
    open FourCell.At using (gap; restrict-inj; connect-inj)

  module At (η : S₊∙ 19 →∙ S₊∙ 18) where
    B = PointedArrow.Cofiber η
    q : B →∙ S₊∙ 20
    q = connecting∙ (fst η)

    abstract
      nineteen : Vanishes 19 B
      nineteen = gap η 18 (off 18 17 (<→≢ (0 , refl)))
        (off 17 18 (λ p → <→≢ (0 , refl) (sym p)))

      high : (k : ℕ) → 21 ≤ k → Vanishes k B
      high 0 h = Empty.rec (¬-<-zero h)
      high 1 h = Empty.rec (¬-<-zero (pred-≤-pred h))
      high (suc (suc d)) h = gap η (suc d)
        (off 18 d (λ p → <→≢ (pred-≤-pred h) (sym p)))
        (off 17 (suc d) (λ p → <→≢ (≤-trans (2 , refl) h) (sym p)))

    module Lift (v : S₊∙ 23 →∙ B) {i : 2 ≤ 18} {j : 4 ≤ 20}
      (first : Witness B 18 2 i)
      (second : Witness (PointedArrow.Cofiber (q ∘∙ v)) 20 4 j) where
      private
        h = q ∘∙ v
        module V = PointedArrow v
        module A = Pair 18 22 η v h refl

      abstract
        first-detects : Detects 18 2 V.Cofiber
        first-detects = restrict 17 2 v (off 22 16 (<→≢ (5 , refl)))
          (bottom 16 18 2 (1 , refl) i η (off 18 16 (<→≢ (1 , refl))) PT.∣ first ∣₁)

        second-detects : Detects 20 4 V.Cofiber
        second-detects = transfer 20 4 A.comparison
          (A.lower (off 17 19 (λ p → <→≢ (1 , refl) (sym p))) (off 22 18 (<→≢ (3 , refl)))
            (λ _ → off 22 19 (<→≢ (2 , refl)) _))
          (A.upper (off 19 23 (λ p → <→≢ (3 , refl) (sym p))) (λ y →
            cong (coHomFun∙ {G = ℤ/2} 23 v) (high 23 (2 , refl) y) ∙
              IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} 23 v))))
          (bottom 18 22 4 (3 , refl) j h (off 22 18 (<→≢ (3 , refl))) PT.∣ second ∣₁)

        detects : (y : H 18 V.Cofiber) → ¬ (y ≡ 0ₕ∙ 18)
          → ¬ (SqRed⁺ 20 4 (SqRed⁺ 18 2 y) ≡ 0ₕ∙ 24)
        detects y nz p = nz (first-detects y (second-detects _ p))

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

module Compare {B : Pointed₀} (V : S₊∙ 23 →∙ B) (h : S₊∙ 26 →∙ S₊∙ 23) where
  private module C = CompositeSquares.Compare 21 25 V h
  open C public using (a)
  private
    module A = PointedArrow a
    module Z = PointedArrow (suspMap 25 h)

  gap₁₉ : EmptyAt 19 A.Cofiber
  gap₁₉ = C.gap 17 (off 25 16 (<→≢ (8 , refl))) (off 22 17 (<→≢ (4 , refl)))

  gap₂₁ : EmptyAt 21 A.Cofiber
  gap₂₁ = C.gap 19 (off 25 18 (<→≢ (6 , refl))) (off 22 19 (<→≢ (2 , refl)))

  abstract
    detects : {k : 4 ≤ 24} → Witness Z.Cofiber 24 4 k →
      ((d : ℕ) → 21 ≤ d → EmptyAt d B) → (w : H 24 A.Cofiber) →
      ¬ (coHomFun∙ 24 A.quotient w ≡ 0ₕ∙ 24) → ¬ (SqRed⁺ 24 4 w ≡ 0ₕ∙ 28)
    detects {k} t high = C.Above.detects (2 , refl)
      (high 23 (2 , refl)) (high 24 (3 , refl)) (high 26 (5 , refl)) (high 27 (6 , refl)) 4 {k} refl t
