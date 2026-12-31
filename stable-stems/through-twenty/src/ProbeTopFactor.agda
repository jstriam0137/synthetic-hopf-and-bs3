{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeTopFactor where

-- On the projective test the third-row summand of m contributes
-- nothing to Sq² Sq¹ m. The resulting top class equals Sq²w.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙; SqRed⁺Hom; SqRed⁺-natural)
open import AdamsTerms using (H)
open import TowerProbe using (G; p; r; x; w; a)
import ProbeAdem
import ProbeRows
open import TowerProbeEquations using (module C)
open import ProjectiveOverlap using (clear)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open ST using (∣_∣₂)
open IsGroupHom

private
  module Q = ProbeAdem.Top G using (middle-top)
  module S = AbGroupStr (snd (H G 51))
  module D = AbGroupStr (snd (H G 54))

abstract
  input : ∣ x ∣₂ ≡ ∣ a ∘∙ p ∣₂ S.+ SqRed⁺ 48 3 ∣ r ∣₂
  input = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

  third : SqRed⁺ 51 3 ∣ x ∣₂ ≡ SqRed⁺ 51 3 (SqRed⁺ 48 3 ∣ r ∣₂)
  third = cong (SqRed⁺ 51 3) input ∙ pres· (snd (SqRed⁺Hom {A = G} 51 3))
    ∣ a ∘∙ p ∣₂ (SqRed⁺ 48 3 ∣ r ∣₂)
    ∙ cong₂ D._+_ from-base refl ∙ D.+IdL _
    where
    zero : T.∥ Sq⁺∙ 51 3 ∘∙ a ≡ const∙ _ _ ∥₁
    zero = clear 43 5 _ (isConnectedEM 54) (hLevelEM ℤ/2 54) _
    from-base : SqRed⁺ 51 3 ∣ a ∘∙ p ∣₂ ≡ 0ₕ∙ 54
    from-base = sym (SqRed⁺-natural 51 3 p ∣ a ∣₂)
      ∙ cong (coHomFun∙ 54 p) (Iso.inv ST.PathIdTrunc₀Iso zero)
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl)

  top : C.a ≡ SqRed⁺ 61 2 ∣ w ∣₂
  top = ProbeRows.top
    (cong (λ z → SqRed⁺ 61 2 (SqRed⁺ 60 1 (SqRed⁺ 54 6 z))) third ∙ Q.middle-top ∣ r ∣₂)
