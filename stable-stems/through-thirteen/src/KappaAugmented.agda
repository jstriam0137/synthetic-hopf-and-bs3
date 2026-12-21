{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaAugmented where

-- Attach the four-cell extension and the σ² Moore extension together.
-- The two summands contribute independently in degree 33, which is
-- why the Bockstein must be detected on both of them.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; <→≢; ≤-refl; suc-≤-suc; zero-≤)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Wedge.Base using (∨→∙)
open import Cubical.HITs.Pushout.Base using (inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-map∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
import HopfInvariantOne.Geometry.DegreeTwoSquareDetection as Double
open import ConeSquareTransfer using (H; Detects; EmptyAt; bottom; restrict)
open import WedgeSquares using (module Pair; rise)
import KappaConeComparison as Cone
import FourCell
open IsGroupHom

record Required (Y : Pointed₀) : Type₀ where
  field
    y₁₇ : EmptyAt 17 Y
    y₁₈ : EmptyAt 18 Y
    y₁₉ : EmptyAt 19 Y
    y₂₀ : EmptyAt 20 Y
    y₂₁ : EmptyAt 21 Y
    y₂₂ : EmptyAt 22 Y
    y₂₃ : EmptyAt 23 Y
    y₂₄ : EmptyAt 24 Y
    y₂₅ : EmptyAt 25 Y
    y₂₇ : EmptyAt 27 Y
    y₂₈ : EmptyAt 28 Y
    y₂₉ : EmptyAt 29 Y
    y₃₁ : EmptyAt 31 Y
    four : Detects 26 4 Y
    two : Detects 30 2 Y
    one : Detects 32 1 Y

private
  off = Sphere.Initial.other-degree
  d = Double.doubling 31
  M = PointedArrow.Cofiber d
  module P = Parity.Sphere 16
  abstract
    moore : Detects 32 1 M
    moore = bottom 30 31 1 ≤-refl (suc-≤-suc zero-≤) d (off 31 30 (<→≢ (0 , refl)))
      (Double.all-degree-two 31 (fst d) (Double.degree-two 31))

module Moore where
  private gap = FourCell.At.gap
  abstract
    m₁₇ : EmptyAt 17 M
    m₁₇ = gap d 16 (off 31 15 (<→≢ (15 , refl))) (off 31 16 (<→≢ (14 , refl)))

    m₁₈ : EmptyAt 18 M
    m₁₈ = gap d 17 (off 31 16 (<→≢ (14 , refl))) (off 31 17 (<→≢ (13 , refl)))

    m₁₉ : EmptyAt 19 M
    m₁₉ = gap d 18 (off 31 17 (<→≢ (13 , refl))) (off 31 18 (<→≢ (12 , refl)))

    m₂₀ : EmptyAt 20 M
    m₂₀ = gap d 19 (off 31 18 (<→≢ (12 , refl))) (off 31 19 (<→≢ (11 , refl)))

    m₂₁ : EmptyAt 21 M
    m₂₁ = gap d 20 (off 31 19 (<→≢ (11 , refl))) (off 31 20 (<→≢ (10 , refl)))

    m₂₂ : EmptyAt 22 M
    m₂₂ = gap d 21 (off 31 20 (<→≢ (10 , refl))) (off 31 21 (<→≢ (9 , refl)))

    m₂₃ : EmptyAt 23 M
    m₂₃ = gap d 22 (off 31 21 (<→≢ (9 , refl))) (off 31 22 (<→≢ (8 , refl)))

    m₂₄ : EmptyAt 24 M
    m₂₄ = gap d 23 (off 31 22 (<→≢ (8 , refl))) (off 31 23 (<→≢ (7 , refl)))

    m₂₅ : EmptyAt 25 M
    m₂₅ = gap d 24 (off 31 23 (<→≢ (7 , refl))) (off 31 24 (<→≢ (6 , refl)))

    m₂₇ : EmptyAt 27 M
    m₂₇ = gap d 26 (off 31 25 (<→≢ (5 , refl))) (off 31 26 (<→≢ (4 , refl)))

    m₂₈ : EmptyAt 28 M
    m₂₈ = gap d 27 (off 31 26 (<→≢ (4 , refl))) (off 31 27 (<→≢ (3 , refl)))

    m₂₉ : EmptyAt 29 M
    m₂₉ = gap d 28 (off 31 27 (<→≢ (3 , refl))) (off 31 28 (<→≢ (2 , refl)))

    m₃₁ : EmptyAt 31 M
    m₃₁ = gap d 30 (off 31 29 (<→≢ (1 , refl))) (off 31 30 (<→≢ (0 , refl)))

    m₂₆ : EmptyAt 26 M
    m₂₆ = gap d 25 (off 31 24 (<→≢ (6 , refl))) (off 31 25 (<→≢ (5 , refl)))

    m₃₀ : EmptyAt 30 M
    m₃₀ = gap d 29 (off 31 28 (<→≢ (2 , refl))) (off 31 29 (<→≢ (1 , refl)))
    one : Detects 32 1 M
    one = moore

    lifted : (m : M →∙ S₊∙ 18) → Detects 33 1 (PointedArrow.Cofiber m)
    lifted m = rise 32 1 m (off 17 32 (λ p → <→≢ (14 , refl) (sym p)))
      (off 17 32 (λ p → <→≢ (14 , refl) (sym p))) moore

module For (η : S₊∙ 19 →∙ S₊∙ 18) {Y : Pointed₀} (v : Y →∙ S₊∙ 18) (m : M →∙ S₊∙ 18) where
  Cη = PointedArrow.Cofiber η
  i = PointedArrow.quotient η
  f = i ∘∙ ∨→∙ v m
  X = PointedArrow.Cofiber f
  j = PointedArrow.quotient f
  base = j ∘∙ i

  right : PointedArrow.Cofiber m →∙ X
  right = cofiber-map∙ (fst m) (fst f) inr (fst i) (λ _ → refl)

  left : (b : S₊∙ 26 →∙ Y) (w : S₊∙ 26 →∙ Cη) → i ∘∙ (v ∘∙ b) ≡ w →
    PointedArrow.Cofiber w →∙ X
  left b w p = cofiber-map∙ (fst w) (fst f) (λ x → inl (fst b x)) (λ x → x)
    (λ x → sym (cong (λ t → fst t x) p))

  private
    open Moore hiding (one)
    module C = Cone.Lower.At η
    module W = Pair Y M
    module F = Exact.Functor ℤ/2 18
    gap = FourCell.At.gap

  abstract
    seven : (x : H 27 X) → coHomFun∙ 34 right (SqRed⁺ 27 7 x) ≡ 0ₕ∙ 34
    seven x = SqRed⁺-natural 27 7 right x ∙ cong (SqRed⁺ 27 7)
      (gap m 26 m₂₆ (off 17 26 (λ p → <→≢ (8 , refl) (sym p))) _)
      ∙ pres1 (snd (SqRed⁺Hom 27 7))

  module Cells (r : Required Y) where
    private
      module R = Required r
      abstract
        start : EmptyAt 18 W.W
        start = W.At.gap 18 R.y₁₈ m₁₈

    abstract
      gap₁₉ : EmptyAt 19 X
      gap₁₉ = gap f 18 start C.nineteen

      gap₂₁ : EmptyAt 21 X
      gap₂₁ = gap f 20 (W.At.gap 20 R.y₂₀ m₂₀) (C.high 21 (0 , refl))

      gap₂₂ : EmptyAt 22 X
      gap₂₂ = gap f 21 (W.At.gap 21 R.y₂₁ m₂₁) (C.high 22 (1 , refl))

      gap₂₃ : EmptyAt 23 X
      gap₂₃ = gap f 22 (W.At.gap 22 R.y₂₂ m₂₂) (C.high 23 (2 , refl))

      gap₂₄ : EmptyAt 24 X
      gap₂₄ = gap f 23 (W.At.gap 23 R.y₂₃ m₂₃) (C.high 24 (3 , refl))

      gap₂₅ : EmptyAt 25 X
      gap₂₅ = gap f 24 (W.At.gap 24 R.y₂₄ m₂₄) (C.high 25 (4 , refl))

      gap₂₆ : EmptyAt 26 X
      gap₂₆ = gap f 25 (W.At.gap 25 R.y₂₅ m₂₅) (C.high 26 (5 , refl))

      gap₂₈ : EmptyAt 28 X
      gap₂₈ = gap f 27 (W.At.gap 27 R.y₂₇ m₂₇) (C.high 28 (7 , refl))

      gap₂₉ : EmptyAt 29 X
      gap₂₉ = gap f 28 (W.At.gap 28 R.y₂₈ m₂₈) (C.high 29 (8 , refl))

      gap₃₀ : EmptyAt 30 X
      gap₃₀ = gap f 29 (W.At.gap 29 R.y₂₉ m₂₉) (C.high 30 (9 , refl))

      gap₃₂ : EmptyAt 32 X
      gap₃₂ = gap f 31 (W.At.gap 31 R.y₃₁ m₃₁) (C.high 32 (11 , refl))

      four : Detects 27 4 X
      four = rise 26 4 f (C.high 27 (6 , refl)) (C.high 30 (9 , refl))
        (W.At.detect 26 4 R.four (λ x _ → m₂₆ x))

      two : Detects 31 2 X
      two = rise 30 2 f (C.high 31 (10 , refl)) (C.high 32 (11 , refl))
        (W.At.detect 30 2 R.two (λ x _ → m₃₀ x))

      one : Detects 33 1 X
      one = rise 32 1 f (C.high 33 (12 , refl)) (C.high 33 (12 , refl))
        (W.At.detect 32 1 R.one moore)

      lower : {k : 2 ≤ 18} → Witness Cη 18 2 k → Detects 18 2 X
      lower {k} t = restrict 17 2 f (W.At.gap 17 R.y₁₇ m₁₇)
        (bottom 16 18 2 (1 , refl) k η (off 18 16 (<→≢ (1 , refl))) T.∣ t ∣₁)

      exists : {k : 2 ≤ 18} → Witness Cη 18 2 k →
        T.∥ Σ[ x ∈ H 18 X ] (¬ (coHomFun∙ 18 base x ≡ 0ₕ∙ 18)) × (¬ (SqRed⁺ 18 2 x ≡ 0ₕ∙ 20)) ∥₁
      exists t = T.rec T.squash₁ step
        (Exact.Exact.kernel-to-image η ℤ/2 18 ∣ P.I.fundamental ∣₂ ((off 18 17 (<→≢ (0 , refl))) _))
        where
        step : (Σ[ z ∈ H 18 Cη ] coHomFun∙ 18 i z ≡ ∣ P.I.fundamental ∣₂) →
          T.∥ Σ[ x ∈ H 18 X ] (¬ (coHomFun∙ 18 base x ≡ 0ₕ∙ 18)) × (¬ (SqRed⁺ 18 2 x ≡ 0ₕ∙ 20)) ∥₁
        step (z , p) = T.map read (Exact.Exact.kernel-to-image f ℤ/2 18 z (start _))
          where
          read : (Σ[ x ∈ H 18 X ] coHomFun∙ 18 j x ≡ z) →
            Σ[ x ∈ H 18 X ] (¬ (coHomFun∙ 18 base x ≡ 0ₕ∙ 18)) × (¬ (SqRed⁺ 18 2 x ≡ 0ₕ∙ 20))
          read (x , q) = x , nz , λ h → nz (cong (coHomFun∙ 18 base) (lower t x h)
            ∙ pres1 (snd (coHomHom∙ 18 base)))
            where
            nz : ¬ (coHomFun∙ 18 base x ≡ 0ₕ∙ 18)
            nz a = P.fundamental-nonzero (sym p ∙ cong (coHomFun∙ 18 i) (sym q) ∙ F.compose i j x ∙ a)
