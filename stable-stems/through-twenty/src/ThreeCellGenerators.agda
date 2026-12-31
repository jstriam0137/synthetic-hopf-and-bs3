{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeCellGenerators where

-- The marked bottom class of D generates the remaining two classes
-- under Sq¹ and Sq². A map realizing that class therefore surjects
-- on all three supported mod-two cohomology groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Sum.Base using (_⊎_)
import Cubical.Data.Sum as Sum
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import ThreeCellNormalized using (D; x; bottom; live; η₆₀)
open import ThreeCellLines using (module U; first; third; first-cases; top-live; top-class)
open import SeparatedCells using (H)
import HopfReader
import SphericalBinaryHit
import MooreEtaCone as M
import BinaryCellRestriction as Cell
open ST using (∣_∣₂)
open IsGroupHom using (pres1)

private
  module A = Cell.At.Away 61 U.c 58 (<→≢ (2 , refl))
  module B = Cell.At.Away 59 M.two 58 (<→≢ (0 , refl)) using (inject; reflect)
  j = U.A.quotient
  i = M.C.quotient

  abstract
    onto : {X : Pointed₀} (n : ℕ) (f : AbGroupHom (coHomRedGr n ℤ/2 X) (coHomRedGr n ℤ/2 D))
      (v : H n X) (y : H n D) → fst f v ≡ y →
      ((z : H n D) → T.∥ (z ≡ 0ₕ∙ n) ⊎ (z ≡ y) ∥₁) → isSurjective f
    onto n f v y e cases z = T.map (Sum.rec (λ t → 0ₕ∙ n , pres1 (snd f) ∙ sym t)
      (λ t → v , e ∙ sym t)) (cases z)

    base : (z : H 60 D) → coHomFun∙ 60 i (coHomFun∙ 60 j z) ≡ coHomFun∙ 60 bottom z
    base = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc g j i)

    gap : (z : H 63 D) → coHomFun∙ 63 j z ≡ 0ₕ∙ 63
    gap z = M.Support.vanishes 61 (λ h → <→≢ (1 , refl) (sym h))
      (λ h → <→≢ (2 , refl) (sym h)) (coHomFun∙ 63 j z)

abstract
  base-rec : (a b : H 60 D) → ¬ (coHomFun∙ 60 bottom a ≡ 0ₕ∙ 60) →
    (coHomFun∙ 60 bottom b ≡ 0ₕ∙ 60) ⊎ (coHomFun∙ 60 bottom b ≡ coHomFun∙ 60 bottom a)
  base-rec a b nz = SphericalBinaryHit.At.cases 58
    (coHomFun∙ 60 bottom a) nz (coHomFun∙ 60 bottom b)

  zero : (z : H 60 D) → coHomFun∙ 60 bottom z ≡ 0ₕ∙ 60 → z ≡ 0ₕ∙ 60
  zero z h = A.inject z (B.inject (coHomFun∙ 60 j z) (base z ∙ h))

  reflect : (z a : H 60 D) → coHomFun∙ 60 bottom z ≡ coHomFun∙ 60 bottom a → z ≡ a
  reflect z a h = A.reflect {x = z} {y = a} (B.reflect {x = coHomFun∙ 60 j z}
    {y = coHomFun∙ 60 j a} (base z ∙ h ∙ sym (base a)))

  base-cases : (a z : H 60 D) → ¬ (coHomFun∙ 60 bottom a ≡ 0ₕ∙ 60) →
    (z ≡ 0ₕ∙ 60) ⊎ (z ≡ a)
  base-cases a z nz = Sum.map (zero z) (reflect z a) (base-rec a z nz)

  bottom-cases : (z : H 60 D) → (z ≡ 0ₕ∙ 60) ⊎ (z ≡ ∣ x ∣₂)
  bottom-cases z = base-cases ∣ x ∣₂ z live

module With (sq : HopfReader.At.Detects 61 2 62 (suspMap 60 η₆₀)) where
  abstract
    top-cases : (z : H 63 D) → T.∥ (z ≡ 0ₕ∙ 63) ⊎ (z ≡ third) ∥₁
    top-cases z = Cell.Top.cases 60 U.c third z
      (λ p → top-live sq (sym (top-class sq) ∙ p)) (gap third) (gap z)

  module At {X Y : Pointed₀} (p : Y →∙ X) (h : D →∙ Y)
      (u : H 60 X) (e : coHomFun∙ 60 h (coHomFun∙ 60 p u) ≡ ∣ x ∣₂) where
    pull : (n : ℕ) → AbGroupHom (coHomRedGr n ℤ/2 X) (coHomRedGr n ℤ/2 D)
    pull n = compGroupHom (coHomHom∙ {G = ℤ/2} n p) (coHomHom∙ n h)

    private
      v = SqRed⁺ 60 1 u
      w = SqRed⁺ 61 2 v

      abstract
        second : fst (pull 61) v ≡ first
        second = cong (coHomFun∙ 61 h) (SqRed⁺-natural 60 1 p u)
          ∙ SqRed⁺-natural 60 1 h (coHomFun∙ 60 p u) ∙ cong (SqRed⁺ 60 1) e

        last : fst (pull 63) w ≡ third
        last = cong (coHomFun∙ 63 h) (SqRed⁺-natural 61 2 p v)
          ∙ SqRed⁺-natural 61 2 h (coHomFun∙ 61 p v) ∙ cong (SqRed⁺ 61 2) second

    abstract
      onto₆₀ : isSurjective (pull 60)
      onto₆₀ = onto 60 (pull 60) u ∣ x ∣₂ e (λ z → T.∣ bottom-cases z ∣₁)

      onto₆₁ : isSurjective (pull 61)
      onto₆₁ = onto 61 (pull 61) v first second first-cases

      onto₆₃ : isSurjective (pull 63)
      onto₆₃ = onto 63 (pull 63) w third last top-cases
