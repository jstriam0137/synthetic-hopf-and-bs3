{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeCalibratedSpace where

-- The comparison fibre is taken with the integral representative of x.
-- This makes the map to the first universal relation strictly specified.
-- The ordinary comparison columns are recovered up to mere homotopy.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TowerProbeComparison using (X; g; c; column; pair)
open import TowerProbe using (G; x)
open import ProbeBeforeSeven using (Y)
open import TwentyRelativeDomain using (add)
open import SuspendedProjectiveClass using (K)
import ProbeBeforeSeven as Pre
import ProbeSecondaryClass as S
import ProbeComparisonEntries as C
import TowerProbeComparison as E
open ST using (∣_∣₂)

Integral = Σ[ a ∈ (G →∙ S.J₀.Z) ] ∣ S.J₀.s ∘∙ a ∣₂ ≡ ∣ x ∣₂
fifth : X →∙ K 53
fifth = add 53 (Sq⁺∙ 51 2 ∘∙ C.ν) (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 47 2 ∘∙ C.χ))

abstract
  along-fifth : T.∥ fifth ≡ column 5 ∥₁
  along-fifth = Iso.fun ST.PathIdTrunc₀Iso
    (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)
      ∙ sym C.fifth ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))

module Using (a : Integral) where
  j : X →∙ S.Z
  j = pair (fst a ∘∙ g) c
  third = S.q ∘∙ j

  q : X →∙ Y
  q = pair third (pair fifth (column 6))

  abstract
    along-third : T.∥ third ≡ column 3 ∥₁
    along-third = Iso.fun ST.PathIdTrunc₀Iso
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl) ∙ same
        ∙ sym C.third ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))
      where
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; _+ₕ∙_)
      open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
      same : coHomFun∙ {G = ℤ/2} 51 g ∣ S.J₀.s ∘∙ fst a ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ C.χ ∣₂ ≡
        ∣ C.α ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ C.χ ∣₂
      same = cong (_+ₕ∙ SqRed⁺ 47 4 ∣ C.χ ∣₂) (cong (coHomFun∙ 51 g) (snd a))

    original : T.∥ q ≡ Pre.q ∥₁
    original = T.map2 (λ p q i → pair (p i) (pair (q i) (column 6))) along-third along-fifth

  module From (U : Pointed₀) (p : U →∙ G) where
    open E.From U p public using (D; to-X)
    f = q ∘∙ to-X
    W = fiber∙ f
    r : W →∙ D
    r = fst , refl
    π = to-X ∘∙ r
    to-U : W →∙ U
    to-U = (fst , refl) ∘∙ r
    to-G = p ∘∙ to-U

    abstract
      same : T.∥ f ≡ Pre.From.f U p ∥₁
      same = T.map (cong (_∘∙ to-X)) original
