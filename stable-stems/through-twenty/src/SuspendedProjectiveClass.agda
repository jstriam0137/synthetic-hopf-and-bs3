{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspendedProjectiveClass where

-- The instability relations on the tautological class give actual
-- nullhomotopies on every suspension of RP∞.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-above)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend; cup-loop-zero)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)

K : ℕ → Pointed₀
K = EM∙ ℤ/2

abstract
  suspend-null : {B : Pointed₀} (n : ℕ) {g : B →∙ K n}
    → g ≡ const∙ _ _ → cup-suspend n g ≡ const∙ _ _
  suspend-null n p = cong (cup-suspend n) p ∙ →∙Homogeneous≡ (isHomogeneousEM (suc n))
    (funExt λ { north → refl ; south → refl ; (merid a i) → λ j → cup-loop-zero n j i })

  unstable : {B : Pointed₀} (n i : ℕ) → n < i → (g : B →∙ K n)
    → Sq⁺∙ n i ∘∙ g ≡ const∙ _ _
  unstable n i h g = →∙Homogeneous≡ (isHomogeneousEM (n + i))
    (funExt λ b → Sq⁺-above n i h (fst g b))

Y : ℕ → Pointed₀
Y zero = K 1
Y (suc k) = Susp∙ (typ (Y k))

line : (k : ℕ) → Y k →∙ K (suc k)
line zero = idfun∙ _
line (suc k) = cup-suspend (suc k) (line k)

abstract
  square : (k i : ℕ) → 1 < i → Sq⁺∙ (suc k) i ∘∙ line k ≡ const∙ _ _
  square zero i h = unstable 1 i h (line 0)
  square (suc k) i h = Sq⁺-cup-suspend (suc k) i (line k)
    ∙ suspend-null (suc k + i) (square k i h)

  after-one : (k i : ℕ) → 2 < i →
    Sq⁺∙ (suc k + 1) i ∘∙ (Sq⁺∙ (suc k) 1 ∘∙ line k) ≡ const∙ _ _
  after-one zero i h = unstable 2 i h (Sq⁺∙ 1 1 ∘∙ line 0)
  after-one (suc k) i h =
    cong (Sq⁺∙ (suc (suc k + 1)) i ∘∙_) (Sq⁺-cup-suspend (suc k) 1 (line k))
    ∙ Sq⁺-cup-suspend (suc k + 1) i (Sq⁺∙ (suc k) 1 ∘∙ line k)
    ∙ suspend-null (suc k + 1 + i) (after-one k i h)
