{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Symbols where

-- Representatives and data-valued induction for the ten primary
-- operations on the three factors of the comparison object.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import ProbeCalibratedBasis using (Y; q₃; q₅)
open import ProbeCalibrationClasses using (Label; word; a₉; a₈₁; a₇₂; a₆₃; a₆₂₁; b₇; b₆₁; b₅₂; b₄₂₁; c₁; q₆)
open import ProbeComparisonProduct using (module Split; _∧c_)
import R43HighData as Data

symbol : Label → Y →∙ K 60
symbol a₉ = Sq⁺∙ 51 9 ∘∙ q₃
symbol a₈₁ = Sq⁺∙ 52 8 ∘∙ (Sq⁺∙ 51 1 ∘∙ q₃)
symbol a₇₂ = Sq⁺∙ 53 7 ∘∙ (Sq⁺∙ 51 2 ∘∙ q₃)
symbol a₆₃ = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 51 3 ∘∙ q₃)
symbol a₆₂₁ = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ q₃))
symbol b₇ = Sq⁺∙ 53 7 ∘∙ q₅
symbol b₆₁ = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 53 1 ∘∙ q₅)
symbol b₅₂ = Sq⁺∙ 55 5 ∘∙ (Sq⁺∙ 53 2 ∘∙ q₅)
symbol b₄₂₁ = Sq⁺∙ 56 4 ∘∙ (Sq⁺∙ 54 2 ∘∙ (Sq⁺∙ 53 1 ∘∙ q₅))
symbol c₁ = Sq⁺∙ 59 1 ∘∙ q₆

represents : (i : Label) → word i ≡ ∣ symbol i ∣₂
represents a₉ = refl
represents a₈₁ = refl
represents a₇₂ = refl
represents a₆₃ = refl
represents a₆₂₁ = refl
represents b₇ = refl
represents b₆₁ = refl
represents b₅₂ = refl
represents b₄₂₁ = refl
represents c₁ = refl

private
  module F = Exact.Functor ℤ/2 60 using (compose; homotopy)
  module T₁ = Split 60 (20 , refl) {K 53} {K 59}
    (isConnectedSubtr 42 12 (isConnectedEM 53)) (isConnectedSubtr 42 18 (isConnectedEM 59))
    using (D; combine; l; p; q; r)
  module T₂ = Split 60 (20 , refl) {K 51} {T₁.D}
    (isConnectedSubtr 42 10 (isConnectedEM 51))
    (isConnectedSubtr 42 12 (isConnectedEM 53) ∧c isConnectedSubtr 42 18 (isConnectedEM 59))
    using (combine; l; q; r)

module For (P : fst (H Y 60) → Type) (neutral : P (0ₕ∙ 60))
    (plus : (x y : fst (H Y 60)) → P x → P y → P (x +ₕ∙ y))
    (on-word : (i : Label) → P (word i)) where
  private
    module Along (n : ℕ) (u : Y →∙ K n) where
      pull = coHomHom∙ {G = ℤ/2} 60 u
      Family : fst (H (K n) 60) → Type
      Family x = P (fst pull x)
      base : Family (0ₕ∙ 60)
      base = subst P (sym (pres1 (snd pull))) neutral
      sum : (x y : fst (H (K n) 60)) → Family x → Family y → Family (x +ₕ∙ y)
      sum x y p q = subst P (sym (pres· (snd pull) x y)) (plus (fst pull x) (fst pull y) p q)
    module B0 = Along 51 q₃ using (Family; base; sum)
    module B1 = Along 53 q₅ using (Family; base; sum)
    module B2 = Along 59 q₆ using (Family; base; sum)
    abstract
      line0 : (x : fst (H (K 51) 60)) → B0.Family x
      line0 = Data.Degree60From51.For.induce B0.Family B0.base B0.sum
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word a₆₂₁))
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word a₆₃))
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word a₇₂))
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word a₈₁))
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word a₉))

      line1 : (x : fst (H (K 53) 60)) → B1.Family x
      line1 = Data.Degree60From53.For.induce B1.Family B1.base B1.sum
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word b₄₂₁))
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word b₅₂))
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word b₆₁))
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word b₇))

      line2 : (x : fst (H (K 59) 60)) → B2.Family x
      line2 = Data.Degree60From59.For.induce B2.Family B2.base B2.sum
        (subst P (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)) (on-word c₁))

      tail : (w : fst (H T₁.D 60)) → P (coHomFun∙ 60 T₂.q w)
      tail w = subst (P) (sym (cong (coHomFun∙ 60 T₂.q) (T₁.combine w)
        ∙ pres· (snd (coHomHom∙ 60 T₂.q)) (coHomFun∙ 60 T₁.p x) (coHomFun∙ 60 T₁.q y)
        ∙ cong₂ _+ₕ∙_ (F.compose T₂.q T₁.p x ∙ F.homotopy _ q₅ (λ _ → refl) x)
                       (F.compose T₂.q T₁.q y ∙ F.homotopy _ q₆ (λ _ → refl) y)))
        (plus _ _ (line1 x) (line2 y))
        where
        x : fst (H (K 53) 60)
        x = coHomFun∙ 60 T₁.l w
        y : fst (H (K 59) 60)
        y = coHomFun∙ 60 T₁.r w

  abstract
    all : (z : fst (H Y 60)) → P z
    all z = subst (P) (sym (T₂.combine z))
      (plus _ _ (line0 (coHomFun∙ 60 T₂.l z)) (tail (coHomFun∙ 60 T₂.r z)))
