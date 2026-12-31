{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCalibrationAxes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; Sq⁺∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (right-inclusion)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open IsGroupHom
open import ProbeCalibratedBasis

open import ProbeCalibrationClasses using (q₆)
open import ProbeBeforeSeven using (pair; q)
open import ProbeComparisonEntries using (iG; ic; jv; ι; misses; v-column; sixth; χ)
open import TowerProbeComparison using (module I)
open import TowerProbe using (G; iv; x)
import ProbeBeforeSeven

-- Three restrictions of a degree-60 class. The first records kernel
-- coordinates. The second and third must vanish on the kernel.
from₃ fromᵥ : K 51 →∙ Y
from₃ = pair (idfun∙ _) (pair (const∙ _ _) (const∙ _ _))
fromᵥ = pair (const∙ _ _) (pair (Sq⁺∙ 51 2) (const∙ _ _))

fromχ : K 46 →∙ Y
fromχ = pair (Sq⁺∙ 47 4 ∘∙ Sq⁺∙ 46 1)
  (pair (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 47 2 ∘∙ Sq⁺∙ 46 1)) (Sq⁺∙ 47 12 ∘∙ Sq⁺∙ 46 1))

private
  module F = Functor ℤ/2 60 using (compose; homotopy)
  module L (X : Pointed₀) (n : ℕ) = AbGroupStr (snd (H X n))
  abstract
    compare : {X : Pointed₀} (a b : X →∙ Y)
      → ∣ q₃ ∘∙ a ∣₂ ≡ ∣ q₃ ∘∙ b ∣₂
      → ∣ q₅ ∘∙ a ∣₂ ≡ ∣ q₅ ∘∙ b ∣₂
      → ∣ q₆ ∘∙ a ∣₂ ≡ ∣ q₆ ∘∙ b ∣₂
      → (z : fst (H Y 60)) → coHomFun∙ 60 a z ≡ coHomFun∙ 60 b z
    compare a b h k l z = T.rec3 (squash₂ _ _)
      (λ p r s → F.homotopy a b (λ t j → fst (p j) t , fst (r j) t , fst (s j) t) z)
      (Iso.fun ST.PathIdTrunc₀Iso h) (Iso.fun ST.PathIdTrunc₀Iso k) (Iso.fun ST.PathIdTrunc₀Iso l)

    zero₆ : ∣ q₆ ∘∙ (q ∘∙ jv) ∣₂ ≡ 0ₕ∙ 59
    zero₆ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)
      ∙ cong (coHomFun∙ 59 jv) sixth
      ∙ SqRed⁺-natural 47 12 jv ∣ χ ∣₂
      ∙ cong (SqRed⁺ 47 12) (cong ∣_∣₂ (constantPointed≡ (χ ∘∙ jv) (funExt λ _ → snd χ)))
      ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 47 12))

abstract
  along-v : (z : fst (H Y 60)) → coHomFun∙ 60 iv (coHomFun∙ 60 (q ∘∙ iG) z)
    ≡ coHomFun∙ 60 fromᵥ z
  along-v z = F.compose iv (q ∘∙ iG) z ∙ F.homotopy _ (q ∘∙ jv) (λ _ → refl) z
    ∙ compare (q ∘∙ jv) fromᵥ
      (misses ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)
        ∙ v-column ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))
      (zero₆ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)) z

module Integral (β : K 46 →∙ I.Z) (e : ∣ I.s ∘∙ β ∣₂ ≡ SqRed⁺ 46 1 (ι 46)) where
  private
    t = ic ∘∙ β
    abstract
      c₃ : ∣ q₃ ∘∙ (q ∘∙ t) ∣₂ ≡ SqRed⁺ 47 4 (SqRed⁺ 46 1 (ι 46))
      c₃ = same ∙ cong₂ _+ₕ∙_ (cong ∣_∣₂ (constantPointed≡ (x ∘∙ (const∙ (K 46) G))
             (funExt λ _ → snd x))) (cong (SqRed⁺ 47 4) e)
        ∙ L.+IdL (K 46) 51 _
        where
        same : ∣ q₃ ∘∙ (q ∘∙ t) ∣₂ ≡ ∣ x ∘∙ (const∙ (K 46) G) ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ I.s ∘∙ β ∣₂
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

      c₅ : ∣ q₅ ∘∙ (q ∘∙ t) ∣₂ ≡ SqRed⁺ 49 4 (SqRed⁺ 47 2 (SqRed⁺ 46 1 (ι 46)))
      c₅ = same ∙ L.+IdL (K 46) 53 _
        ∙ cong₂ _+ₕ∙_ (pres1 (snd (SqRed⁺Hom {A = K 46} 51 2)))
            (cong (λ y → SqRed⁺ 49 4 (SqRed⁺ 47 2 y)) e)
        ∙ L.+IdL (K 46) 53 _
        where
        same : ∣ q₅ ∘∙ (q ∘∙ t) ∣₂ ≡ 0ₕ∙ 53 +ₕ∙
          (SqRed⁺ 51 2 (0ₕ∙ 51) +ₕ∙ SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∘∙ β ∣₂))
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)

      c₆ : ∣ q₆ ∘∙ (q ∘∙ t) ∣₂ ≡ SqRed⁺ 47 12 (SqRed⁺ 46 1 (ι 46))
      c₆ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)
        ∙ cong (coHomFun∙ 59 t) sixth
        ∙ SqRed⁺-natural 47 12 t ∣ χ ∣₂
        ∙ cong (SqRed⁺ 47 12) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 47) refl) ∙ e)

  module Over (U : Pointed₀) (p : U →∙ G) where
    module B = ProbeBeforeSeven.From U p
    h = right-inclusion U I.Z ∘∙ β

    abstract
      restrict : (z : fst (H Y 60)) → coHomFun∙ 60 B.f z ≡ 0ₕ∙ 60 →
        coHomFun∙ 60 fromχ z ≡ 0ₕ∙ 60
      restrict z a = sym (compare (q ∘∙ t) fromχ
        (c₃ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))
        (c₅ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))
        (c₆ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)) z)
        ∙ F.homotopy _ (B.f ∘∙ h) (λ u → cong (fst q) (λ j → snd p (~ j) , fst β u)) z
        ∙ sym (F.compose h B.f z) ∙ cong (coHomFun∙ 60 h) a ∙ pres1 (snd (coHomHom∙ 60 h))
