{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Letters where

-- The low columns restrict to the two nonzero words on the
-- integral factor in each degree. The additional column in degree
-- 54 is already zero on the whole product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import ProbeCalibratedBasis using (Y; q₃; q₅; top)
open import ProbeComparisonEntries using (ic)
open import TowerProbeComparison using (X; module I)
open import PointwiseAdem using (add)
import ProbeCalibratedSpace
import ProbeChosenIntegral as T₀
import R43PrimaryWords as A
import ProbeColumnAdem as B
import PointwiseReduction as First
import R43Comparison
open import ProbeJointInput using (module L)
open import TowerProbeComparison using (g; c)

module U = ProbeCalibratedSpace.Using T₀.chosen
open U public using (q)
a b : fst (H Y 53)
a = SqRed⁺ 51 2 ∣ q₃ ∣₂
b = ∣ q₅ ∣₂
a′ b′ : fst (H Y 54)
a′ = SqRed⁺ 51 3 ∣ q₃ ∣₂
b′ = SqRed⁺ 53 1 ∣ q₅ ∣₂
s = ∣ I.s ∣₂
u v : fst (H I.Z 53)
u = SqRed⁺ 47 6 s
v = SqRed⁺ 49 4 (SqRed⁺ 47 2 s)
u′ v′ : fst (H I.Z 54)
u′ = SqRed⁺ 47 7 s
v′ = SqRed⁺ 49 5 (SqRed⁺ 47 2 s)

letters : (n : ℕ) → AbGroupHom (H Y n) (H X n)
letters n = coHomHom∙ n q
restrict : (n : ℕ) → AbGroupHom (H X n) (H I.Z n)
restrict n = coHomHom∙ n ic
along : (n : ℕ) → AbGroupHom (H Y n) (H I.Z n)
along n = compGroupHom (letters n) (restrict n)

private
  abstract
    third : (z : typ I.Z) → fst U.third (fst ic z) ≡ Sq⁺ 47 4 (fst I.s z)
    third z = cong (λ x → add 51 x (Sq⁺ 47 4 (fst I.s z)))
        (snd (L.s ∘∙ T₀.map))
      ∙ lUnitₖ 51 _

    fifth : (z : typ I.Z) → fst ProbeCalibratedSpace.fifth (fst ic z) ≡
      Sq⁺ 49 4 (Sq⁺ 47 2 (fst I.s z))
    fifth z = cong (λ x → add 53 x (Sq⁺ 49 4 (Sq⁺ 47 2 (fst I.s z))))
      (Sq⁺-zero 51 2) ∙ lUnitₖ 53 _

    close : (z : typ I.Z) → Sq⁺ 47 1 (fst I.s z) ≡ 0ₖ 48
    close z i = fst (First.At.reduction 46 i) z

abstract
  first : fst (along 53) a ≡ u
  first = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) (funExt λ z →
    cong (Sq⁺ 51 2) (third z) ∙ sym (A.sixth (fst I.s z) (close z))))
  second : fst (along 53) b ≡ v
  second = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) (funExt fifth))
  first′ : fst (along 54) a′ ≡ u′
  first′ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) (funExt λ z →
    cong (Sq⁺ 51 3) (third z) ∙ B.three-four (fst I.s z)))
  second′ : fst (along 54) b′ ≡ v′
  second′ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) (funExt λ z →
    cong (Sq⁺ 53 1) (fifth z) ∙ B.first-four (Sq⁺ 47 2 (fst I.s z))))

  drop : fst (letters 54) top ≡ 0ₕ∙ 54
  drop = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) (funExt λ z →
    R43Comparison.first (fst L.s (fst T₀.map (fst g z))) (fst I.s (fst c z))
      (λ i → fst (First.At.reduction 50 i) (fst T₀.map (fst g z)))
      (close (fst c z))))
